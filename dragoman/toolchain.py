"""Toolchain management, per-toolchain Lean tool compilation, and sandboxed Lake project builds."""

import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import time

from .project import parse_lean_version, require
from .prompts import REPO_ROOT
from .sandbox import SandboxConfig, sandboxed

LEAN_SRC_DIR = os.path.join(REPO_ROOT, "dragoman", "lean")
LEAN_SOURCE_FILES = (
    "ListDecls.lean",
    "RtElab.lean",
    "RtCheck.lean",
    "Shim/Lake.lean",
    "Shim/Which.lean",
    "Shim/Git.lean",
)
TOOL_BINARIES = ("listdecls", "rtelab", "rtcheck", "rtshim_lake", "rtshim_which", "rtshim_git")

# Pinned lean4export commits matching Comparator's tags per Lean version (design section 4).
COMPARATOR_EXPORT_PINS = {
    "v4.32.0-rc1": "3de59f1",
    "v4.32.0": "4e7915201d3f9f04470d9eae002fa695f7cdc589",
    "v4.33.0-rc1": "af5aa64",
    "v4.33.0-rc2": "9fb131bb100eb32ccf6836f14e4f8328d13b6792",
    "v4.33.0": "15f6055e299ad5b89345e533cc2192f4cc00f659",
    "v4.33.1": "15f6055e299ad5b89345e533cc2192f4cc00f659",
    "v4.34.0": "076e8e57707e813375e8f9da8bf989799ace9680",
    "v4.35.0": "5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe",
}

SERIES_EXPORT_PINS = {
    (4, 32): "4e7915201d3f9f04470d9eae002fa695f7cdc589",
    (4, 33): "15f6055e299ad5b89345e533cc2192f4cc00f659",
    (4, 34): "076e8e57707e813375e8f9da8bf989799ace9680",
    (4, 35): "5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe",
}

BUILT_LINE = re.compile(r"\[(\d+)/(\d+)\] (Built|Replayed) (\S+)(?: \(([\d.]+)(ms|s)\))?")


def lean4export_rev_for(toolchain_str):
    info = parse_lean_version(toolchain_str)
    tag = info["tag"]
    if tag in COMPARATOR_EXPORT_PINS:
        return COMPARATOR_EXPORT_PINS[tag]
    major, minor, _, _ = info["tuple"]
    rev = SERIES_EXPORT_PINS.get((major, minor))
    require(rev is not None, "no lean4export pin configured for Lean %s" % tag)
    return rev


def toolchain_slug(toolchain_str):
    info = parse_lean_version(toolchain_str)
    return info["full"].replace("/", "--").replace(":", "---")


def default_elan_home():
    if os.environ.get("ELAN_HOME"):
        return os.path.abspath(os.environ["ELAN_HOME"])
    return os.path.expanduser("~/.elan")


def ensure_toolchain(toolchain_str, elan_home=None):
    info = parse_lean_version(toolchain_str)
    eh = os.path.abspath(elan_home or default_elan_home())
    slug = toolchain_slug(info["full"])
    tc_dir = os.path.join(eh, "toolchains", slug)
    if os.path.exists(os.path.join(tc_dir, "bin", "lean")):
        return tc_dir
    env = dict(os.environ, ELAN_HOME=eh)
    elan_bin = os.path.join(eh, "bin", "elan")
    cmd = [elan_bin if os.path.exists(elan_bin) else "elan", "toolchain", "install", info["full"]]
    subprocess.run(cmd, env=env, check=True)
    require(os.path.exists(os.path.join(tc_dir, "bin", "lean")),
            "elan did not populate expected toolchain path %s" % tc_dir)
    return tc_dir


def _lean_sources_sha256():
    h = hashlib.sha256()
    for rel in LEAN_SOURCE_FILES:
        h.update(rel.encode("utf-8") + b"\0")
        h.update(open(os.path.join(LEAN_SRC_DIR, rel), "rb").read())
    return h.hexdigest()


def ensure_tools(toolchain_str, work_dir, *, elan_home=None, export_seed_repo=None):
    """Build Dragoman's Lean tools + lean4export for `toolchain_str`, reusing cached builds."""
    tc_dir = ensure_toolchain(toolchain_str, elan_home=elan_home)
    info = parse_lean_version(toolchain_str)
    slug = toolchain_slug(info["full"])
    exp_rev = lean4export_rev_for(info["full"])
    src_sha = _lean_sources_sha256()

    tc_work = os.path.join(os.path.abspath(work_dir), "toolchains", slug)
    build_proj = os.path.join(tc_work, "src")
    bin_dir = os.path.join(tc_work, "bin")
    stamp_path = os.path.join(tc_work, "stamp.json")
    expected_stamp = {
        "toolchain": info["full"],
        "lean4export_rev": exp_rev,
        "sources_sha256": src_sha,
    }
    all_bins = list(TOOL_BINARIES) + ["lean4export"]
    if os.path.exists(stamp_path):
        try:
            old = json.load(open(stamp_path, encoding="utf-8"))
            if old == expected_stamp and all(os.path.exists(os.path.join(bin_dir, b)) for b in all_bins):
                return tc_dir, bin_dir
        except ValueError:
            pass

    os.makedirs(os.path.join(build_proj, "Shim"), exist_ok=True)
    os.makedirs(os.path.join(build_proj, ".lake", "packages"), exist_ok=True)
    os.makedirs(bin_dir, exist_ok=True)
    for rel in LEAN_SOURCE_FILES:
        shutil.copy2(os.path.join(LEAN_SRC_DIR, rel), os.path.join(build_proj, rel))
    with open(os.path.join(build_proj, "lean-toolchain"), "w", encoding="utf-8") as f:
        f.write(info["full"] + "\n")

    lakefile = (
        'name = "roundtrip-tools"\n'
        'defaultTargets = ["listdecls", "rtelab", "rtcheck", "rtshim_lake", "rtshim_which", "rtshim_git"]\n\n'
        '[[require]]\nname = "lean4export"\ngit = "https://github.com/leanprover/lean4export"\n'
        f'rev = "{exp_rev}"\n\n'
        '[[lean_exe]]\nname = "listdecls"\nroot = "ListDecls"\nsupportInterpreter = true\n\n'
        '[[lean_exe]]\nname = "rtelab"\nroot = "RtElab"\nsupportInterpreter = true\n\n'
        '[[lean_exe]]\nname = "rtcheck"\nroot = "RtCheck"\nsupportInterpreter = true\n\n'
        '[[lean_exe]]\nname = "rtshim_lake"\nroot = "Shim.Lake"\n\n'
        '[[lean_exe]]\nname = "rtshim_which"\nroot = "Shim.Which"\n\n'
        '[[lean_exe]]\nname = "rtshim_git"\nroot = "Shim.Git"\n'
    )
    with open(os.path.join(build_proj, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write(lakefile)

    exp_dir = os.path.join(build_proj, ".lake", "packages", "lean4export")
    if not os.path.exists(os.path.join(exp_dir, ".git")):
        seed = export_seed_repo or os.environ.get("DRAGOMAN_EXPORT_CACHE")
        url = seed or "https://github.com/leanprover/lean4export"
        subprocess.run(["git", "clone", "--quiet", url, exp_dir], check=True)
    chk = subprocess.run(["git", "-C", exp_dir, "cat-file", "-e", exp_rev + "^{commit}"], capture_output=True)
    if chk.returncode != 0:
        subprocess.run(["git", "-C", exp_dir, "remote", "set-url", "origin",
                        "https://github.com/leanprover/lean4export"], check=True)
        subprocess.run(["git", "-C", exp_dir, "fetch", "--quiet", "origin", exp_rev], check=True)
    subprocess.run(["git", "-C", exp_dir, "checkout", "--quiet", "--force", exp_rev], check=True)
    resolved_rev = subprocess.run(["git", "-C", exp_dir, "rev-parse", "HEAD"],
                                  check=True, capture_output=True, text=True).stdout.strip()

    manifest = {
        "version": "1.1.0",
        "packagesDir": ".lake/packages",
        "packages": [{
            "url": "https://github.com/leanprover/lean4export",
            "type": "git",
            "subDir": None,
            "scope": "",
            "rev": resolved_rev,
            "name": "lean4export",
            "manifestFile": "lake-manifest.json",
            "inputRev": resolved_rev,
            "inherited": False,
            "configFile": "lakefile.toml",
        }],
        "name": "«roundtrip-tools»",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    with open(os.path.join(build_proj, "lake-manifest.json"), "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=1)
        f.write("\n")

    env = dict(os.environ)
    env["PATH"] = os.path.join(tc_dir, "bin") + os.pathsep + env.get("PATH", "")
    subprocess.run(["lake", "build", "lean4export"], cwd=build_proj, env=env, check=True)
    subprocess.run(["lake", "build"], cwd=build_proj, env=env, check=True)

    for b in TOOL_BINARIES:
        src_b = os.path.join(build_proj, ".lake", "build", "bin", b)
        dst_b = os.path.join(bin_dir, b)
        if os.path.exists(dst_b):
            os.remove(dst_b)
        os.link(src_b, dst_b)
    exp_bin = os.path.join(exp_dir, ".lake", "build", "bin", "lean4export")
    dst_exp = os.path.join(bin_dir, "lean4export")
    if os.path.exists(dst_exp):
        os.remove(dst_exp)
    os.link(exp_bin, dst_exp)

    with open(stamp_path, "w", encoding="utf-8") as f:
        json.dump(expected_stamp, f, indent=2, sort_keys=True)
        f.write("\n")
    return tc_dir, bin_dir


def host_info():
    model = ""
    if os.path.exists("/proc/cpuinfo"):
        for line in open("/proc/cpuinfo", encoding="utf-8", errors="replace"):
            if line.startswith("model name"):
                model = line.split(":", 1)[1].strip()
                break
    mem_kib = 0
    if os.path.exists("/proc/meminfo"):
        for line in open("/proc/meminfo", encoding="utf-8", errors="replace"):
            if line.startswith("MemTotal"):
                mem_kib = int(line.split()[1])
                break
    du = shutil.disk_usage("/")
    return {
        "cpu_model": model or platform.processor(),
        "cpus": os.cpu_count(),
        "mem_total_kib": mem_kib,
        "disk_total_bytes": du.total,
        "os": platform.platform(),
        "kernel": platform.release(),
    }


def ensure_project_packages(project, tc_dir):
    """Populate .lake/packages at pinned manifest commits before entering the networkless sandbox."""
    if not project.packages:
        return
    pkg_root = os.path.join(project.root, project.manifest.get("packagesDir", ".lake/packages"))
    missing = [p for p in project.packages if not os.path.isdir(os.path.join(pkg_root, p["name"], ".git"))]
    if not missing:
        return
    os.makedirs(pkg_root, exist_ok=True)
    for p in missing:
        if p.get("type") != "git":
            continue
        dest = os.path.join(pkg_root, p["name"])
        shutil.rmtree(dest, ignore_errors=True)
        url = p["url"]
        rev = p["rev"]
        subprocess.run(["git", "init", "-q", dest], check=True)
        subprocess.run(["git", "-C", dest, "remote", "add", "origin", url], check=True)
        subprocess.run(["git", "-C", dest, "fetch", "--quiet", "--tags", "--depth", "1", "origin", rev], check=True)
        subprocess.run(["git", "-C", dest, "checkout", "--quiet", "FETCH_HEAD"], check=True)


def fetch_mathlib_cache(project, tc_dir):
    if not project.mathlib_rev:
        return
    env = dict(os.environ)
    env["PATH"] = os.path.join(tc_dir, "bin") + os.pathsep + env.get("PATH", "")
    subprocess.run(["lake", "exe", "cache", "get"], cwd=project.root, env=env, check=True)
    if any(p.get("name") == "proofwidgets" for p in project.packages):
        subprocess.run(["lake", "build", "proofwidgets:extraDep"], cwd=project.root, env=env, check=False)


def build_project(project, tc_dir, work_dir, *, landrun, targets=None, mathlib_cache=False,
                  out_record_path=None, events_path=None, log_path=None,
                  timeout=7200, memory_mib=16384, max_procs=512, disk_mib=24576, max_files=600000):
    """Build a Lake project inside the networkless sandbox and record build metrics."""
    ensure_project_packages(project, tc_dir)
    if mathlib_cache:
        fetch_mathlib_cache(project, tc_dir)

    os.makedirs(work_dir, exist_ok=True)
    lean_ver = subprocess.run([os.path.join(tc_dir, "bin", "lean"), "--version"],
                              capture_output=True, text=True, check=True).stdout.strip()
    lake_dir = os.path.join(project.root, ".lake")
    os.makedirs(lake_dir, exist_ok=True)
    if os.geteuid() == 0:
        subprocess.run(["chown", "-R", "0:0", lake_dir], check=True)

    build_targets = list(targets) if targets else list(project.default_targets)
    argv = [os.path.join(tc_dir, "bin", "lake"), "build"] + build_targets
    sb_cfg = SandboxConfig(
        landrun=os.path.abspath(landrun),
        toolchain=os.path.abspath(tc_dir),
        work=os.path.abspath(work_dir),
        memory_mib=memory_mib,
        max_procs=max_procs,
        disk_mib=disk_mib,
        max_files=max_files,
        archive=project.root,
    )
    read_exec = [os.path.abspath(tc_dir)]
    if os.path.exists("/usr/bin/git"):
        read_exec.append("/usr/bin/git")
        for sdir in ("/lib", "/lib64", "/usr/lib", "/usr/lib64"):
            if os.path.exists(sdir) and sdir not in read_exec:
                read_exec.append(sdir)

    events_f = open(events_path, "a", encoding="utf-8") if events_path else None
    log_f = open(log_path, "a", encoding="utf-8") if log_path else None
    modules_built = 0
    started = round(time.time(), 1)

    def handle_line(line):
        nonlocal modules_built
        if log_f:
            log_f.write(line)
            log_f.flush()
        m = BUILT_LINE.search(line)
        if m and m.group(3) == "Built":
            modules_built += 1
            secs = None
            if m.group(5):
                secs = float(m.group(5)) / (1000.0 if m.group(6) == "ms" else 1.0)
            if events_f:
                events_f.write(json.dumps({
                    "module": m.group(4),
                    "lake_seconds": secs,
                    "at_unix": round(time.time(), 1),
                }, sort_keys=True) + "\n")
                events_f.flush()

    try:
        res = sandboxed(
            sb_cfg,
            argv,
            read=[project.root],
            read_exec=read_exec,
            write_exec=[lake_dir],
            env=[("PATH", os.pathsep.join([os.path.join(tc_dir, "bin"), "/usr/bin"])),
                 ("HOME", "/tmp"),
                 ("GIT_CONFIG_COUNT", "1"),
                 ("GIT_CONFIG_KEY_0", "safe.directory"),
                 ("GIT_CONFIG_VALUE_0", "*")],
            timeout=timeout,
            cwd=project.root,
            read_proc=True,
            on_line=handle_line,
        )
    finally:
        if events_f:
            events_f.close()
        if log_f:
            log_f.close()

    subprocess.run(["chmod", "-R", "a+rX", lake_dir], check=False)
    ended = round(time.time(), 1)
    rec = {
        "project": project.name,
        "commit": project.commit,
        "toolchain": project.toolchain,
        "lean_version": lean_ver,
        "targets": build_targets,
        "host": host_info(),
        "started_unix": started,
        "ended_unix": ended,
        "wall_seconds": res["seconds"],
        "cpu_seconds": res["cpu_seconds"],
        "cpu_user_seconds": res["cpu_user_seconds"],
        "cpu_system_seconds": res["cpu_system_seconds"],
        "peak_rss_kib": res["peak_rss_kib"],
        "exit_code": res["exit"],
        "limit": res["limit"],
        "cgroup": res["cgroup"],
        "modules_built": modules_built,
        "status": "complete" if res["exit"] == 0 and not res["limit"] else "failed",
    }
    if out_record_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_record_path)), exist_ok=True)
        with open(out_record_path, "w", encoding="utf-8") as f:
            json.dump(rec, f, indent=2, sort_keys=True)
            f.write("\n")
    require(res["exit"] == 0 and not res["limit"],
            "sandboxed lake build failed (exit=%s, limit=%s): %s" % (res["exit"], res["limit"], res["output"][-1500:]))
    return rec
