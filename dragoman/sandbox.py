"""Isolated Linux namespace, chroot, cgroup, tmpfs, capability-drop, and Landlock sandbox."""

import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import tempfile
import threading
import time
import uuid
from dataclasses import dataclass

from .prompts import REPO_ROOT as PKG_REPO_ROOT

OUTPUT_CAP = 4 << 20
FSIZE = 2 << 30
SYSTEM_RO = ["/lib", "/lib64", "/usr/lib", "/usr/lib64"]
SANDBOX_BINS = ["/usr/bin/prlimit", "/usr/bin/setpriv"]


@dataclass
class SandboxConfig:
    landrun: str
    toolchain: str
    work: str
    memory_mib: int = 6144
    max_procs: int = 256
    disk_mib: int = 4096
    max_files: int = 100000
    cpu_factor: float = 4.0
    tstack_kib: int = 8192
    archive: str | None = None
    synthetic_dir: str | None = None


def cgroup_lock(*, exclusive):
    import fcntl
    path = os.path.join(tempfile.gettempdir(), "rtgrade-cgroup.lock")
    fd = os.open(path, os.O_CREAT | os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, 0o644)
    lock = os.fdopen(fd, "rb")
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise OSError("invalid cgroup lock file")
        fcntl.flock(fd, (fcntl.LOCK_EX | fcntl.LOCK_NB) if exclusive else fcntl.LOCK_SH)
    except BaseException:
        lock.close()
        raise
    return lock


def scrub_paths(text, work, scratch=None, *, archive=None, toolchain=None, synthetic=None, repo_root=None):
    paths = (
        (scratch, "<check>"),
        (work, "<work>"),
        (synthetic, "<synthetic>"),
        (archive, "<archive>"),
        (toolchain, "<toolchain>"),
        (repo_root or PKG_REPO_ROOT, "<repo>"),
    )
    for path, label in paths:
        if path:
            for prefix in (os.path.abspath(path), os.path.realpath(path)):
                text = text.replace(prefix + os.sep, label + "/")
    return text


class Cgroup:
    """Control group enforcing kernel memory and task limits on one sandbox."""

    def __init__(self, mem_bytes, max_tasks):
        self.lock = cgroup_lock(exclusive=False)
        self.paths, self.kind = [], None
        name = "rtgrade-%s" % uuid.uuid4().hex[:12]
        base = "/sys/fs/cgroup"
        try:
            if os.path.exists(os.path.join(base, "cgroup.controllers")):
                p = os.path.join(base, name)
                os.mkdir(p)
                self.paths = [p]
                self._w(p, "memory.max", mem_bytes)
                self._w(p, "memory.swap.max", 0, optional=True)
                self._w(p, "pids.max", max_tasks)
                self.kind = "v2"
            elif os.path.isdir(os.path.join(base, "memory")) and os.path.isdir(os.path.join(base, "pids")):
                pm, pp = os.path.join(base, "memory", name), os.path.join(base, "pids", name)
                os.mkdir(pm)
                self.paths.append(pm)
                os.mkdir(pp)
                self.paths.append(pp)
                self._w(pm, "memory.limit_in_bytes", mem_bytes)
                self._w(pm, "memory.memsw.limit_in_bytes", mem_bytes, optional=True)
                self._w(pp, "pids.max", max_tasks)
                self.kind = "v1"
        except OSError:
            self.close()
            self.paths, self.kind = [], None

    @staticmethod
    def _w(p, f, v, optional=False):
        try:
            with open(os.path.join(p, f), "w") as h:
                h.write(str(v))
        except OSError:
            if not optional:
                raise

    def join_command(self):
        return ["echo $$ > %s" % shlex.quote(os.path.join(p, "cgroup.procs")) for p in self.paths]

    def _read(self, p, f):
        try:
            return open(os.path.join(p, f)).read()
        except OSError:
            return ""

    def peak_kib(self):
        for p in self.paths:
            v = self._read(p, "memory.max_usage_in_bytes") or self._read(p, "memory.peak")
            if v.strip().isdigit():
                return int(v) // 1024
        return None

    def limit_hit(self):
        for p in self.paths:
            ev = self._read(p, "memory.events") + self._read(p, "memory.oom_control")
            m = re.search(r"oom_kill (\d+)", ev)
            if m and int(m.group(1)) > 0:
                return "memory"
            m = re.search(r"max (\d+)", self._read(p, "pids.events"))
            if m and int(m.group(1)) > 0:
                return "processes"
        return None

    def kill_all(self):
        for p in self.paths:
            for pid in self._read(p, "cgroup.procs").split():
                try:
                    os.kill(int(pid), signal.SIGKILL)
                except (OSError, ValueError):
                    pass

    @staticmethod
    def sweep_mounts(work):
        prefixes = [os.path.join(work, d) + os.sep for d in ("scratch", "grading", "sandbox-roots")]
        try:
            lines = open("/proc/self/mounts").read().splitlines()
        except OSError:
            return
        for line in lines:
            parts = line.split()
            if len(parts) > 2 and parts[2] == "tmpfs" and any(parts[1].startswith(p) for p in prefixes):
                subprocess.run(["umount", "-l", parts[1]], capture_output=True)

    @staticmethod
    def sweep():
        try:
            lease = cgroup_lock(exclusive=True)
        except BlockingIOError:
            return
        with lease:
            Cgroup._sweep_empty()

    @staticmethod
    def _sweep_empty():
        base = "/sys/fs/cgroup"
        for d in [base, os.path.join(base, "memory"), os.path.join(base, "pids")]:
            try:
                names = [n for n in os.listdir(d) if n.startswith("rtgrade-")]
            except OSError:
                continue
            for n in names:
                try:
                    os.rmdir(os.path.join(d, n))
                except OSError:
                    pass

    def close(self):
        for _ in range(50):
            self.kill_all()
            if all(not self._read(p, "cgroup.procs").split() for p in self.paths):
                break
            time.sleep(0.1)
        for p in self.paths:
            try:
                os.rmdir(p)
            except OSError:
                pass
        self.lock.close()


class ScratchMount:
    """Size-limited tmpfs over a scratch folder."""

    def __init__(self, path, size_mib, max_files):
        self.path = path
        r = subprocess.run(
            ["mount", "-t", "tmpfs", "-o",
             "size=%dm,nr_inodes=%d,mode=755,nosuid,nodev,noexec" % (size_mib, max_files + 16),
             "tmpfs", path],
            capture_output=True,
        )
        self.mounted = r.returncode == 0

    def full(self):
        if not self.mounted:
            return False
        st = os.statvfs(self.path)
        return st.f_bavail * st.f_frsize < (1 << 20) or st.f_favail < 2

    def close(self):
        if self.mounted:
            subprocess.run(["umount", "-l", self.path], capture_output=True)
            self.mounted = False


def safe_copy(dir_path, rel_parts, dst, limit):
    """Copy dir_path/rel_parts... to dst without following any link."""
    flags = os.O_RDONLY | os.O_NOFOLLOW
    try:
        fd = os.open(dir_path, flags | os.O_DIRECTORY)
    except OSError as e:
        return "cannot open %s: %s" % (dir_path, e.strerror)
    try:
        for part in rel_parts[:-1]:
            nfd = os.open(part, flags | os.O_DIRECTORY, dir_fd=fd)
            os.close(fd)
            fd = nfd
        f = os.open(rel_parts[-1], flags | os.O_NONBLOCK, dir_fd=fd)
    except OSError as e:
        os.close(fd)
        return "cannot open %s: %s" % ("/".join(rel_parts), e.strerror)
    os.close(fd)
    try:
        st = os.fstat(f)
        if not stat.S_ISREG(st.st_mode):
            return "%s is not a regular file" % "/".join(rel_parts)
        if st.st_size > limit:
            return "%s is larger than %d bytes" % ("/".join(rel_parts), limit)
        with os.fdopen(f, "rb", closefd=False) as src, open(dst, "wb") as out:
            shutil.copyfileobj(src, out)
        return None
    finally:
        os.close(f)


def _tree(pid):
    seen, stack = [], [pid]
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.append(p)
        try:
            for tid in os.listdir("/proc/%d/task" % p):
                try:
                    with open("/proc/%d/task/%s/children" % (p, tid)) as f:
                        stack += [int(x) for x in f.read().split()]
                except OSError:
                    pass
        except OSError:
            pass
    return seen


def _status(pid):
    rss, threads = 0, 1
    try:
        with open("/proc/%d/status" % pid) as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    rss = int(line.split()[1])
                elif line.startswith("Threads:"):
                    threads = int(line.split()[1])
    except OSError:
        pass
    return rss, threads


def _usage(path, max_files):
    total, count, stack = 0, 0, [path]
    while stack and count <= max_files:
        d = stack.pop()
        try:
            with os.scandir(d) as it:
                for e in it:
                    count += 1
                    try:
                        st = e.stat(follow_symlinks=False)
                    except OSError:
                        continue
                    total += st.st_blocks * 512
                    if stat.S_ISDIR(st.st_mode):
                        stack.append(e.path)
        except OSError:
            pass
    return total, count


def run_limited(cmd, args, timeout, cgroup, watch_dirs=(), cpu_limit=None, on_line=None):
    mem_kib, max_tasks = args.memory_mib * 1024, args.max_procs
    disk_bytes, max_files = args.disk_mib << 20, args.max_files
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    buf = bytearray()

    def reader():
        partial = b""
        for chunk in iter(lambda: p.stdout.read(65536), b""):
            buf.extend(chunk)
            if len(buf) > OUTPUT_CAP:
                del buf[:len(buf) - OUTPUT_CAP]
            if on_line is not None:
                partial += chunk
                while b"\n" in partial:
                    ln, partial = partial.split(b"\n", 1)
                    on_line(ln.decode("utf-8", "replace") + "\n")
        if on_line is not None and partial:
            on_line(partial.decode("utf-8", "replace"))

    th = threading.Thread(target=reader, daemon=True)
    th.start()
    start = time.time()
    peak, limit, last_disk = 0, None, 0.0
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            break
        tree = _tree(p.pid)
        rss, tasks = 0, 0
        for q in tree:
            r, t = _status(q)
            rss += r
            tasks += t
        peak = max(peak, rss)
        if limit is None:
            limit = cgroup.limit_hit() if cgroup.kind else None
        if limit is None:
            if cgroup.kind is None and rss > mem_kib:
                limit = "memory"
            elif cgroup.kind is None and tasks > max_tasks:
                limit = "processes"
            elif time.time() - start > timeout:
                limit = "time"
            elif watch_dirs and time.time() - last_disk > 1.0:
                last_disk = time.time()
                for d in watch_dirs:
                    used, files = _usage(d, max_files)
                    if used > disk_bytes or files > max_files:
                        limit = "disk"
        if limit:
            cgroup.kill_all()
            for q in reversed(tree):
                try:
                    os.kill(q, signal.SIGKILL)
                except OSError:
                    pass
        time.sleep(0.2)
    p.returncode = os.waitstatus_to_exitcode(status)
    th.join(10)
    limit = limit or cgroup.limit_hit()
    cpu_used = ru.ru_utime + ru.ru_stime
    if limit is None and cpu_limit is not None and p.returncode != 0 and cpu_used >= cpu_limit - 1:
        limit = "cpu"
    peak_cg = cgroup.peak_kib()
    return {
        "exit": p.returncode,
        "output": buf.decode("utf-8", "replace"),
        "seconds": round(time.time() - start, 1),
        "peak_rss_kib": peak_cg if peak_cg is not None else max(peak, ru.ru_maxrss),
        "limit": limit,
        "cgroup": cgroup.kind,
        "cpu_seconds": round(cpu_used, 1),
        "cpu_user_seconds": round(ru.ru_utime, 1),
        "cpu_system_seconds": round(ru.ru_stime, 1),
    }


def sandboxed(args, argv, read=(), read_exec=(), write=(), write_exec=(), env=(), timeout=600,
              cwd=None, read_proc=False, on_line=None):
    """Run argv inside isolated Linux namespaces, chroot, cgroup, capability drop, and Landlock."""
    for w in list(write) + list(write_exec):
        os.makedirs(w, exist_ok=True)
    lr = [args.landrun, "--ldd", "--add-exec"]
    for p in read_exec:
        lr += ["--rox", p]
    for p in read:
        lr += ["--ro", p]
    for p in write:
        lr += ["--rw", p]
    for p in write_exec:
        lr += ["--rwx", p]
    lr += ["--ro", "/dev/urandom", "--rw", "/dev/null"]
    if read_proc:
        lr += ["--ro", "/proc"]
    for k, v in list(env) + [("LEAN_SYSROOT", args.toolchain)]:
        lr += ["--env", "%s=%s" % (k, v)]
    root = os.path.join(args.work, "sandbox-roots", uuid.uuid4().hex[:12])
    os.makedirs(root)
    binds = [(p, "ro,nosuid,nodev") for p in SYSTEM_RO if os.path.exists(p)]
    binds += [(p, "ro,nosuid,nodev") for p in SANDBOX_BINS + [args.landrun] + (["/usr/bin/env"] if cwd else [])]
    binds += [(p, "ro,nosuid,nodev") for p in read_exec if p not in SANDBOX_BINS + [args.landrun]]
    inside = lambda p, ds: any(p == d or p.startswith(d.rstrip(os.sep) + os.sep) for d in ds)
    binds += [(p, "ro,nosuid,nodev,noexec") for p in read if not inside(p, read_exec)]
    binds += [(p, "nosuid,nodev,noexec") for p in write]
    binds += [(p, "nosuid,nodev") for p in write_exec]
    binds.sort(key=lambda b: (b[0].count(os.sep), b[0]))
    q = shlex.quote
    cg = Cgroup(args.memory_mib << 20, args.max_procs)
    steps = cg.join_command() + [
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=64m tmpfs %s" % q(root),
        "mkdir -p %s/proc %s/tmp %s/run" % (q(root), q(root), q(root)),
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=16m tmpfs %s/tmp" % q(root),
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=1m tmpfs %s/run" % q(root),
    ]
    for p, mode in binds:
        t = root + p
        if os.path.isdir(p):
            steps.append("mkdir -p %s" % q(t))
        else:
            steps += ["mkdir -p %s" % q(os.path.dirname(t)), "if [ ! -e %s ]; then touch %s; fi" % (q(t), q(t))]
        steps += ["mount --bind %s %s" % (q(p), q(t)), "mount -o remount,bind,%s %s" % (mode, q(t))]
    for dev in ("/dev/null", "/dev/urandom"):
        steps += [
            "mkdir -p %s/dev" % q(root),
            "touch %s%s" % (q(root), dev),
            "mount --bind %s %s%s" % (dev, q(root), dev),
        ]
    steps += ["mount -t proc -o ro,nosuid,nodev,noexec proc %s/proc" % q(root)]
    inner = " && ".join(steps) + ' && /usr/sbin/chroot %s "$@"' % q(root)
    cpu = int(getattr(args, "cpu_factor", 4) * timeout)
    tstack_kib = getattr(args, "tstack_kib", 8192)
    drop = [
        "/usr/bin/prlimit", "--core=0", "--fsize=%d" % FSIZE, "--stack=%d" % (tstack_kib * 1024),
        "--cpu=%d:%d" % (cpu, cpu + 5), "--",
        "/usr/bin/setpriv", "--inh-caps=-all", "--ambient-caps=-all", "--bounding-set=-all",
        "--securebits=+noroot,+noroot_locked,+no_setuid_fixup,+no_setuid_fixup_locked,+keep_caps_locked",
        "--no-new-privs", "--",
    ]
    if cwd:
        drop += ["/usr/bin/env", "-C", cwd, "--"]
    cmd = [
        "setpriv", "--pdeathsig", "KILL", "--",
        "unshare", "--net", "--mount", "--pid", "--fork", "--kill-child", "--uts", "--ipc",
        "--propagation", "private", "--", "/bin/sh", "-c", inner, "sh",
    ] + drop + lr + ["--"] + list(argv)
    all_write = list(write) + list(write_exec)
    try:
        result = run_limited(cmd, args, timeout, cg, watch_dirs=all_write, cpu_limit=cpu, on_line=on_line)
        result["output"] = scrub_paths(
            result["output"], args.work, all_write[0] if all_write else None,
            archive=getattr(args, "archive", None),
            toolchain=args.toolchain,
            synthetic=getattr(args, "synthetic_dir", None),
        )
        return result
    finally:
        cg.close()
        try:
            os.rmdir(root)
        except OSError:
            pass
