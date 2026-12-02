"""Sandboxed candidate admission, elaboration (rtelab), kernel check (rtcheck), and Comparator strict check."""

import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import time

from . import metrics
from .inputs import package_libs
from .lean_lex import header, scrub
from .project import parse_header, require
from .prompts import REPO_ROOT
from .sandbox import Cgroup, SandboxConfig, ScratchMount, safe_copy, sandboxed, scrub_paths

STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
STANDARD_AXIOM_NAMES = ["propext", "Quot.sound", "Classical.choice"]

GRADER_FILES = [
    "dragoman/grade.py",
    "dragoman/sandbox.py",
    "dragoman/lean_lex.py",
    "dragoman/metrics.py",
    "dragoman/project.py",
    "dragoman/inputs.py",
    "dragoman/lean/RtElab.lean",
    "dragoman/lean/RtCheck.lean",
    "dragoman/lean/Shim/Lake.lean",
    "dragoman/lean/Shim/Which.lean",
    "dragoman/lean/Shim/Git.lean",
    "dragoman/comparator/v4.33.0-ports.patch",
]

CANDIDATE_MODULE = "RoundTrip.Candidate"
NAME_OK = re.compile(r"^[A-Za-z0-9_.-]+$")
DEFEQ_HEARTBEATS = 200000
EQUIV_ATTEMPTS = 10
EQUIV_STRATEGIES = 9
EQUIV_TIMEOUT = 360
EQUIV_FILE = re.compile(r"^Proof[0-9a-f]+-[0-9]+\.(lean|out)$")
EQUIV_REF = re.compile(r"equiv/(Proof[0-9a-f]+-(?:[0-9]+|\*)\.lean)")
MODULE_PARTS = (".olean", ".olean.server", ".olean.private", ".ir")
STAMP = re.compile(r"^(\d+) (start|header processed|commands elaborated|export written)(?:: .*)?$")
OPEN_FENCE = re.compile(r"(?m)^[ \t]{0,3}(`{3,}|~{3,})[^\n]*\n")
ATTR_OPEN = re.compile(r"@\[|(?<![\w.'])attribute\s*\[")


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def grader_version():
    h = hashlib.sha256()
    for f in GRADER_FILES:
        h.update(f.encode("utf-8") + b"\0")
        h.update(open(os.path.join(REPO_ROOT, f), "rb").read())
    return h.hexdigest()[:16]


def equiv_memory_mib(memory_mib):
    return max(1024, memory_mib // 2)


def equiv_check_seconds(candidates):
    return 2 * EQUIV_ATTEMPTS * EQUIV_TIMEOUT * candidates


def missing_equiv_files(rows, folder):
    have = set(os.listdir(folder)) if os.path.isdir(folder) else set()
    missing = []
    for r in rows:
        for ref in EQUIV_REF.findall(" ".join(r.get(k) or "" for k in ("note", "kernel_note"))):
            if "*" in ref:
                pre = ref.split("*")[0]
                ok = any(f.startswith(pre) and f.endswith(".lean") and f[:-5] + ".out" in have for f in have)
            else:
                ok = ref in have and ref[:-5] + ".out" in have
            if not ok and ref not in missing:
                missing.append(ref)
    return missing


def extract_lean(text, bare):
    if bare:
        return text, False
    m = OPEN_FENCE.search(text)
    if not m:
        return None, False
    fence = m.group(1)
    close = re.compile(r"(?m)^[ \t]{0,3}%s%s*[ \t]*$" % (re.escape(fence), re.escape(fence[0])))
    c = close.search(text, m.end())
    code, truncated = (text[m.end():], True) if c is None else (text[m.end():c.start()], False)
    if not code.strip():
        return None, truncated
    return code, truncated


def kw(*words):
    return re.compile(r"(?<![\w.'«!?])(?:%s)(?![\w'!?»])" % "|".join(re.escape(w) for w in words))


FATAL = [
    (kw("axiom"), "axiom"),
    (kw("opaque"), "opaque"),
    (kw("unsafe"), "unsafe"),
    (kw("native_decide"), "native_decide"),
    (re.compile(r"\+native(?![\w'])|(?<![\w.])native\s*:=\s*true\b|(?<![\w'])(?:Lean\.)?ofReduce(?:Bool|Nat)(?![\w'])"),
     "native evaluation"),
    (kw("implemented_by"), "implemented_by"),
    (kw("extern"), "extern"),
    (kw("initialize", "builtin_initialize"), "initialize"),
    (kw("macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
        "simproc", "dsimproc", "simproc_decl", "dsimproc_decl"), "macro, syntax, elab or simproc command"),
    (re.compile(r"#eval|#guard(?![\w'])|(?<![\w.'«])(?:run_cmd|run_elab|run_meta|run_tac)(?![\w'»])"),
     "#eval, #guard, run_cmd or run_tac"),
    (re.compile(r"(?<![\w.])set_option\s+(?:debug|trace\.debug)\b"), "debug option"),
    (re.compile(r"eval%"), "eval%"),
    (kw("by_elab", "binder_predicate", "test_extern", "cbv_simproc", "cbv_simproc_decl", "plausible",
        "slim_check", "add_aesop_rules", "polyrith", "register_simp_attr", "register_option"),
     "a command or tactic that runs code"),
    (re.compile(r"(?<![\w'.«])builtin_\w+"), "a builtin command"),
    (re.compile(r"#(?:leansearch|loogle|moogle)\b"), "a search command"),
    (re.compile(r"(?<![\w'.«])(?:Lean\.)?reduce(?:Bool|Nat)(?![\w'])"), "native evaluation"),
    (re.compile(r"\baesop\??\s*\([^)]*\badd\b"), "aesop (add ...)"),
    (re.compile(r"(?<![\w'.«!?])(?:[\w'.]*\.)?(?:IO|EIO|BaseIO|TacticM|MetaM|CoreM|TermElabM|CommandElabM|MacroM|"
                r"RuleTac|SingleRuleTac|TacGen|unsafeBaseIO|unsafeIO|unsafeEIO|loadDynlib)(?![\w'!?»])"
                r"|(?<![\w'.«])(?:Lean\.(?:Elab|Meta|Parser|Compiler|Environment)|System)\.\w"),
     "Lean's meta-programming or IO"),
]

ALLOWED_ATTRS = {
    "instance", "simp", "to_additive", "expose", "no_expose", "simps", "deprecated", "reassoc", "to_dual",
    "norm_cast", "push_cast", "fun_prop", "ext", "reducible", "irreducible", "semireducible",
    "instance_reducible", "implicit_reducible", "gcongr", "inherit_doc", "grind", "stacks", "kerodon",
    "wikidata", "lmfdb", "elab_as_elim", "elab_without_expected_type", "to_fun", "aesop", "nolint",
    "mk_iff", "mfld_simps", "continuity", "measurability", "compactness", "closedness", "mono", "coe",
    "elementwise", "trans", "symm", "refl", "congr", "nontriviality", "push", "pull", "push_end",
    "pull_end", "bound", "bound_forward", "rclike_simps", "parity_simps", "rify_simps", "qify_simps",
    "zify_simps", "integral_simps", "ghost_simps", "coassoc_simps", "functor_norm", "monad_norm",
    "polynomial_pre", "polynomial_post", "polynomial_infer_base", "int_toBitVec", "fin_omega",
    "reduce_mod_char", "arith_mult", "enat_to_nat_coe", "enat_to_nat_top", "pnat_to_nat_coe",
    "sheaf_restrict", "mon_tauto", "typevec", "pp_with_univ", "pp_nodot", "pp_using_anonymous_constructor",
    "match_pattern", "alias_in", "to_app", "inline", "noinline", "macro_inline", "specialize",
    "induction_eliminator", "cases_eliminator", "notation_class", "univ_out_params", "default_instance",
    "algebraize", "is_poly", "higher_order", "use_set_notation_for_order", "set_notation_for_order",
    "to_set_notation", "class", "defeq", "backward_defeq", "eqns", "recursor", "variable_alias",
    "to_additive_dont_translate", "to_additive_ignore_args", "to_additive_do_translate",
    "to_dual_dont_translate", "to_dual_ignore_args", "to_dual_do_translate", "local", "scoped",
}


def _close_bracket(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "[":
            depth += 1
        elif s[j] == "]":
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def _split_top(s, sep=","):
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def attribute_names(body):
    names = []
    for m in ATTR_OPEN.finditer(body):
        start = m.end() - 1
        inner = body[start + 1:_close_bracket(body, start)]
        stack = [inner]
        while stack:
            text = stack.pop()
            for part in _split_top(text):
                words = part.strip().split()
                while words and words[0] in ("local", "scoped", "-"):
                    words = words[1:]
                if words:
                    names.append(re.split(r"[(\"\[{]", words[0].lstrip("-"))[0].rstrip("!?↓←*"))
                for a in re.finditer(r"\battr\s*:=\s*", part):
                    rest = part[a.end():]
                    stack.append(rest.split(")")[0])
    return [n for n in names if n]


DEFAULT_ALLOWED_IMPORT_PREFIXES = ("Mathlib", "Batteries", "Std")


def admit(code, item_id, module_exists=None, allowed_prefixes=DEFAULT_ALLOWED_IMPORT_PREFIXES):
    """Stage 1 admission check. Returns (ok, failure_code, detail, imports)."""
    if code is None:
        return False, "E1", "no Lean code block", []
    info, _, _ = header(code)
    imports = info["imports"]
    if info["prelude"]:
        return False, "E2", "prelude is not allowed", imports
    first = "RoundTrip.Context.%s" % item_id
    if not imports or imports[0] != first:
        return False, "E2", "the first import must be %s" % first, imports
    bad = [m for m in imports[1:] if not any(m == p or m.startswith(p + ".") for p in allowed_prefixes)]
    if bad:
        return False, "E2", "imports outside the whitelist: %s" % ", ".join(bad), imports
    if module_exists is not None:
        missing = [m for m in imports[1:] if not module_exists(m)]
        if missing:
            return False, "E2", "imports of modules that do not exist: %s" % ", ".join(missing), imports
    body = scrub(code, blank_strings=True)
    for pat, what in FATAL:
        if pat.search(body):
            return False, "E2", "forbidden construct: %s" % what, imports
    attrs = attribute_names(body)
    bad_attrs = sorted({a for a in attrs if a not in ALLOWED_ATTRS})
    if bad_attrs:
        return False, "E2", "attributes outside the allowlist: %s" % ", ".join(bad_attrs), imports
    for m in ATTR_OPEN.finditer(body):
        start = m.end() - 1
        inner = body[start + 1:_close_bracket(body, start)]
        if re.search(r"\baesop\b", inner) and re.search(r"\btactic\b", inner):
            return False, "E2", "an aesop rule that runs a tactic", imports
    return True, None, "", imports


def module_olean(lib, module):
    return os.path.join(lib, *module.split(".")) + ".olean"


def make_identity_candidate_code(src_text, item_id, project_modules_set, allowed_prefixes=DEFAULT_ALLOWED_IMPORT_PREFIXES):
    """Rewrite an original module's header into a candidate importing RoundTrip.Context.<item_id> + allowed library imports."""
    info, scrubbed_text, body_start = header(src_text)
    kept_imps = [
        m for m in info["imports"]
        if m not in project_modules_set and any(m == p or m.startswith(p + ".") for p in allowed_prefixes)
    ]
    imp_kw = "public import" if info.get("module") else "import"
    prefix = ["module", ""] if info.get("module") else []
    hdr = prefix + ["%s RoundTrip.Context.%s" % (imp_kw, item_id)] + ["%s %s" % (imp_kw, m) for m in kept_imps]
    rest = scrubbed_text[body_start:].lstrip("\n")
    return "\n".join(hdr) + ("\n\n" + rest if rest else "\n")


def prepare_farm(work_dir, harness_build_dir, project_root, item, modules):
    """Per-item folder of compiled closure files (excluding the item itself) + RoundTrip.Context.<id>."""
    rel_id = item["id"].replace(".", os.sep)
    farm = os.path.join(work_dir, "sandbox", rel_id, "lib", "lean")
    src_lib = os.path.join(project_root, ".lake", "build", "lib", "lean")
    need = set()
    pending = [item["module"]] if modules else []
    while pending:
        with open(os.path.join(project_root, modules[pending.pop()]), encoding="utf-8") as src:
            _, imports = parse_header(src.read())
        for name in imports:
            if name in modules and name not in need:
                need.add(name)
                pending.append(name)
    need = sorted(need)
    require(item["module"] not in need, "the item is in its own closure")
    ctx = module_olean(os.path.join(harness_build_dir, "lib", "lean"), "RoundTrip.Context." + item["id"])
    require(os.path.exists(ctx), "context file not compiled: %s" % ctx)

    def stamp(p):
        st = os.stat(p)
        return [st.st_ino, st.st_size, st.st_mtime_ns]

    want = {m: stamp(module_olean(src_lib, m)) for m in need if os.path.exists(module_olean(src_lib, m))}
    require(len(want) == len(need), "not built yet: %s" % ", ".join(m for m in need if m not in want))
    ctx_hash = sha256_bytes(open(ctx, "rb").read())
    marker = os.path.join(work_dir, "sandbox", rel_id, "farm.json")
    if os.path.exists(marker):
        try:
            old = json.load(open(marker))
            if old.get("modules") == want and old.get("context_sha256") == ctx_hash and all(
                os.path.exists(module_olean(farm, m)) and stamp(module_olean(farm, m)) == want[m] for m in need
            ):
                return farm
        except ValueError:
            pass
    if os.path.exists(farm):
        shutil.rmtree(farm)
    os.makedirs(farm, exist_ok=True)
    for m in need:
        base_src = module_olean(src_lib, m)[:-len(".olean")]
        base_dst = module_olean(farm, m)[:-len(".olean")]
        os.makedirs(os.path.dirname(base_dst), exist_ok=True)
        for part in MODULE_PARTS:
            if os.path.exists(base_src + part):
                os.link(base_src + part, base_dst + part)
    base_ctx_src = ctx[:-len(".olean")]
    base_ctx_dst = module_olean(farm, "RoundTrip.Context." + item["id"])[:-len(".olean")]
    os.makedirs(os.path.dirname(base_ctx_dst), exist_ok=True)
    for part in MODULE_PARTS:
        if os.path.exists(base_ctx_src + part):
            shutil.copy2(base_ctx_src + part, base_ctx_dst + part)
    os.makedirs(os.path.dirname(marker), exist_ok=True)
    with open(marker, "w", encoding="utf-8") as f:
        json.dump({"modules": want, "context_sha256": ctx_hash}, f)
    return farm


def require_unreachable(paths, item, project_root, src_dirs=()):
    """Verify none of the elaboration sandbox readable folders holds the item's module, challenge, or sources."""
    rel = item["module"].replace(".", os.sep)
    challenge = os.path.join("RoundTrip", "Challenge", *item["id"].split("."))
    src = os.path.realpath(os.path.join(project_root, item["path"]))
    real_srcs = [os.path.realpath(sd) for sd in src_dirs]
    for p in paths:
        rp = os.path.realpath(p)
        require(rp != src and not src.startswith(rp + os.sep),
                "a sandbox folder contains the module source: %s" % p)
        for rsd in real_srcs:
            require(rp != rsd and not rsd.startswith(rp + os.sep),
                    "a sandbox folder contains a project source root: %s" % p)
        for r in (rel, challenge):
            for ext in (".olean", ".ilean", ".olean.server", ".olean.private", ".ir", ".c", ".lean"):
                require(not os.path.exists(os.path.join(rp, r + ext)),
                        "a sandbox folder holds %s%s: %s" % (r, ext, p))


class StrictCheck:
    """Sandboxed Comparator strict check using toolchain-matched lean4export."""

    def __init__(self, sb_cfg, tools_dir, comparator_dir, harness_build_dir, item, farm, libs, toolchain_lib, *,
                 challenge_module=None, challenge_olean_root=None, theorem_names=None, permitted_axioms=None,
                 check_timeout=1200):
        self.sb_cfg = sb_cfg
        self.tools_dir = tools_dir
        self.item = item
        self.farm = farm
        self.libs = libs
        self.toolchain_lib = toolchain_lib
        self.check_timeout = check_timeout
        self.bin = os.path.join(comparator_dir, ".lake", "build", "bin", "comparator")
        tc_export = os.path.join(tools_dir, "lean4export")
        comp_export = os.path.join(comparator_dir, ".lake", "packages", "lean4export", ".lake", "build", "bin", "lean4export")
        self.export = tc_export if os.path.exists(tc_export) else comp_export
        require(os.path.exists(self.bin) and os.path.exists(self.export),
                "Comparator or lean4export binary missing (%s, %s)" % (self.bin, self.export))

        self.challenge_module = challenge_module or ("RoundTrip.Challenge." + item["id"])
        chal_base = challenge_olean_root or os.path.join(harness_build_dir, "lib", "lean")
        self.challenge = module_olean(chal_base, self.challenge_module)
        require(os.path.exists(self.challenge), "challenge file not compiled: %s" % self.challenge)
        self.challenge_olean_root = chal_base
        self.extra_challenge_oleans = {}
        if challenge_module and challenge_olean_root:
            # Include any project modules other than the candidate's own module that Challenge may import.
            for dirpath, _, fnames in os.walk(challenge_olean_root):
                for fn in fnames:
                    if fn.endswith(".olean"):
                        full_p = os.path.join(dirpath, fn)
                        rel_m = os.path.relpath(full_p, challenge_olean_root)[:-len(".olean")].replace(os.sep, ".")
                        if rel_m != item["module"] and rel_m != challenge_module:
                            self.extra_challenge_oleans[rel_m] = full_p
        self.context = module_olean(farm, "RoundTrip.Context." + item["id"])
        self.theorem_names = list(theorem_names or [item["anchor"]])
        self.permitted_axioms = list(permitted_axioms or STANDARD_AXIOM_NAMES)
        self.shim = os.path.join(sb_cfg.work, "comparator-shim-%s" % os.path.basename(os.path.dirname(tools_dir)))
        os.makedirs(self.shim, exist_ok=True)
        for name in ("lake", "which", "git"):
            shutil.copy2(os.path.join(tools_dir, "rtshim_" + name), os.path.join(self.shim, name))

    def identity(self):
        return {
            "comparator_sha256": sha256_bytes(open(self.bin, "rb").read()),
            "lean4export_sha256": sha256_bytes(open(self.export, "rb").read()),
        }

    def run(self, j):
        d = os.path.join(j["grading"], "strict")
        lib, proj = os.path.join(d, "lib"), os.path.join(d, "project")
        for m, src in [("RoundTrip.Context." + self.item["id"], self.context),
                       (self.challenge_module, self.challenge)] + sorted(self.extra_challenge_oleans.items()):
            base_src = src[:-len(".olean")]
            base_dst = module_olean(lib, m)[:-len(".olean")]
            os.makedirs(os.path.dirname(base_dst), exist_ok=True)
            for part in MODULE_PARTS:
                if os.path.exists(base_src + part) and not os.path.exists(base_dst + part):
                    shutil.copy2(base_src + part, base_dst + part)
        for part in MODULE_PARTS:
            src = os.path.join(j["grading"], "Candidate" + part)
            if os.path.exists(src):
                dst_p = os.path.join(lib, "RoundTrip", "Candidate" + part)
                os.makedirs(os.path.dirname(dst_p), exist_ok=True)
                shutil.copy2(src, dst_p)
        os.makedirs(proj, exist_ok=True)
        with open(os.path.join(proj, "config.json"), "w", encoding="utf-8") as h:
            json.dump({
                "challenge_module": self.challenge_module,
                "solution_module": CANDIDATE_MODULE,
                "theorem_names": self.theorem_names,
                "permitted_axioms": self.permitted_axioms,
                "enable_nanoda": False,
            }, h)
        extra_ro = [lib, self.farm] + self.libs
        env = [
            ("PATH", os.pathsep.join([self.shim, os.path.join(self.sb_cfg.toolchain, "bin")])),
            ("LEAN_PATH", os.pathsep.join([lib, self.farm] + self.libs + [self.toolchain_lib])),
            ("COMPARATOR_LANDRUN", self.sb_cfg.landrun),
            ("COMPARATOR_LEAN4EXPORT", self.export),
            ("LEAN_ABORT_ON_PANIC", "1"),
        ]
        r = sandboxed(
            self.sb_cfg,
            [self.bin, "config.json"],
            read=extra_ro,
            read_exec=[self.sb_cfg.toolchain, os.path.dirname(self.bin), os.path.dirname(self.export),
                       self.shim, self.sb_cfg.landrun],
            write=[proj],
            env=env,
            timeout=self.check_timeout,
            cwd=proj,
            read_proc=True,
        )
        with open(os.path.join(d, "comparator.log"), "w", encoding="utf-8") as h:
            h.write(r["output"])
        out = r["output"].replace(os.path.realpath(d) + os.sep, "<check>/")
        out = out.replace(os.path.realpath(self.sb_cfg.work) + os.sep, "<work>/")
        if r["limit"]:
            verdict = {"result": "limit", "message": r["limit"]}
        elif r["exit"] == 0 and "Your solution is okay!" in out:
            verdict = {"result": "pass", "message": "Your solution is okay!"}
        else:
            msgs = [m.strip() for m in re.findall(r"uncaught exception: (.*)", out)]
            reasons = [m for m in msgs if not re.match(r"^Child exited with \d+$", m)]
            msg = reasons[0] if reasons else msgs[-1] if msgs else "exit code %s" % r["exit"]
            verdict = {"result": "fail", "message": msg[:500]}
        return verdict, r["seconds"]


def stamp_times(output):
    out, last = {}, None
    keys = {
        "header processed": "header_seconds",
        "commands elaborated": "elaboration_seconds",
        "export written": "export_seconds",
    }
    for line in output.splitlines():
        m = STAMP.match(line.strip())
        if not m:
            continue
        ms, what = int(m.group(1)), m.group(2)
        if last is not None and what in keys:
            out[keys[what]] = round((ms - last) / 1000.0, 1)
        last = ms
    return out


def target_failure_code(row):
    if not row["statement_pass"]:
        return {"missing": "E4", "dropped": "E4", "kernel_rejected": "E4", "blocked": "E5"}.get(row["status"], "E6")
    if not row["full_pass"]:
        if row["elaboration_status"] in ("proof stubbed", "sorry") or "sorryAx" in row["axioms"]:
            return "E7"
        return "E8"
    return None


class BadOutput(Exception):
    pass


def checked_rows(check):
    rows = check.get("targets")
    if not isinstance(rows, list) or not isinstance(check.get("kernel_rejected"), list):
        raise BadOutput("checker output")
    for r in rows:
        for k, t in (("name", str), ("status", str), ("statement_pass", bool), ("kernel_pass", bool),
                     ("axioms", list), ("mathlib_modules", list), ("original_mathlib_modules", list),
                     ("elaboration_status", str), ("outcome", str), ("equiv_timeouts", int)):
            if not isinstance(r.get(k), t):
                raise BadOutput("checker row field %s" % k)
    return rows


def grade_one(rec, j, check, item, original_src, original_mathlib):
    e = j["elab"]
    rec["resources"] = dict(
        stamp_times(e["output"]),
        wall_seconds=e["seconds"],
        cpu_seconds=e["cpu_seconds"],
        peak_rss_kib=e["peak_rss_kib"],
        limit=e["limit"],
        exit=e["exit"],
        cgroup=e["cgroup"],
    )
    if j.get("forbidden") and not e["limit"] and e["exit"] == 0:
        rec["failure_code"] = "E2"
        rec["detail"] = "found by Lean's parser: %s" % j["forbidden"]
        return
    if e["limit"] or e["exit"] != 0 or j["copy_errors"]:
        rec["failure_code"] = "E3"
        why = {
            "time": "the time limit",
            "cpu": "the CPU-time limit",
            "memory": "the memory limit",
            "processes": "the task limit",
            "disk": "the disk limit",
        }.get(e["limit"])
        rec["detail"] = ("elaboration stopped at %s" % why) if why else (
            "elaboration did not finish (exit %s)%s"
            % (e["exit"], ": " + "; ".join(j["copy_errors"]) if j["copy_errors"] else "")
        )
        return
    code_text = j["code"]
    rec["s4"] = metrics.size_ratios(code_text, original_src)
    rec["s5a"] = metrics.import_relation(metrics.mathlib_imports(code_text), original_mathlib)
    try:
        report = json.load(open(os.path.join(j["grading"], "report.json")))
        if not isinstance(report, dict) or not isinstance(report.get("messages", []), list):
            raise BadOutput("report")
        msgs = report.get("messages", [])
        rec["clean_compile"] = report.get("clean_compile") if isinstance(report.get("clean_compile"), bool) else None
        rec["errors"] = report.get("errors") if isinstance(report.get("errors"), int) else None
        rec["messages"] = [m for m in msgs[:50] if isinstance(m, dict)]
        rec["header_mismatch"] = report.get("imports") != j["imports"]
    except (ValueError, RecursionError, BadOutput, AttributeError, TypeError, OSError):
        rec["clean_compile"], rec["errors"], rec["messages"], rec["header_mismatch"] = None, None, [], None
        rec["report_unreadable"] = True
    if check is None or "error" in check:
        rec["failure_code"] = "E3"
        rec["detail"] = "the checker did not finish" if check is None else (
            "the checker failed: %s" % str(check["error"])[:500]
        )
        return
    rows = []
    for t in checked_rows(check):
        row = dict(t)
        row["full_pass"] = bool(
            row["statement_pass"] and set(row["axioms"]) <= STANDARD_AXIOMS and not check["kernel_rejected"]
        )
        rows.append(row)
    rec["kernel_rejected"] = check["kernel_rejected"]
    rec["targets"] = rows
    cand_mods = sorted({m for r in rows for m in r["mathlib_modules"]})
    orig_mods = sorted({m for r in rows for m in r["original_mathlib_modules"]})
    rec["s5b_jaccard"] = metrics.jaccard(cand_mods, orig_mods)

    n = len(rows)
    rec["outcomes"] = {k: sum(1 for r in rows if r.get("outcome") == k) for k in ("correct", "wrong", "not_decided")}
    rec["equiv_timeouts"] = sum(r["equiv_timeouts"] for r in rows)
    rec["equiv_files_missing"] = missing_equiv_files(rows, os.path.join(j["grading"], "equiv"))
    rec["equiv_skipped"] = bool(j.get("equiv_skipped"))

    if n == 0:
        no_rej = not check["kernel_rejected"]
        rec["kernel_coverage"] = 1.0 if no_rej else 0.0
        rec["statement_coverage"] = 1.0
        rec["full_coverage"] = 1.0 if no_rej else 0.0
        rec["kernel_pass"] = no_rej
        rec["statement_pass"] = True
        rec["full_pass"] = no_rej
        rec["failure_code"] = None if no_rej else "E4"
        return

    rec["kernel_coverage"] = round(sum(r["kernel_pass"] for r in rows) / n, 4)
    rec["statement_coverage"] = round(sum(r["statement_pass"] for r in rows) / n, 4)
    rec["full_coverage"] = round(sum(r["full_pass"] for r in rows) / n, 4)

    if item.get("anchor"):
        anch = next(r for r in rows if r["name"] == item["anchor"])
        rec["kernel_pass"] = anch["kernel_pass"]
        rec["statement_pass"] = anch["statement_pass"]
        rec["full_pass"] = anch["full_pass"]
        rec["failure_code"] = target_failure_code(anch)
    else:
        no_rej = not check["kernel_rejected"]
        rec["statement_pass"] = all(r["statement_pass"] for r in rows)
        rec["kernel_pass"] = no_rej and all(r["kernel_pass"] for r in rows)
        rec["full_pass"] = no_rej and all(r["full_pass"] for r in rows)
        first_fail = next((target_failure_code(r) for r in rows if target_failure_code(r) is not None), None)
        rec["failure_code"] = first_fail if not rec["full_pass"] else None

    if "traps" in item:
        by_name = {r["name"]: r for r in rows}
        rec["traps"] = {
            k: {
                "target": tname,
                "survived": by_name[tname]["statement_pass"],
                "kernel_survived": by_name[tname]["kernel_pass"],
                "status": by_name[tname]["status"],
            }
            for k, tname in sorted(item["traps"].items())
        }


def grade_candidates(project, tc_dir, tools_dir, landrun, work_dir, prepared_item, candidate_inputs, out_dir, *,
                     comparator_dir=None, timeout=1800, check_timeout=1200, cpu_factor=4.0,
                     memory_mib=6144, max_procs=256, disk_mib=4096, max_files=100000,
                     jobs_workers=1, check_each=False, keep_scratch=False):
    """Grade one or more candidate files/blobs for a prepared module item.

    `candidate_inputs`: list of file/directory paths OR list of `(name, bytes_data, is_bare_lean)` tuples.
    Returns `(records_dict, run_meta)`.
    """
    import fcntl
    work_dir = os.path.abspath(work_dir)
    out_dir = os.path.abspath(out_dir)
    tc_dir = os.path.abspath(tc_dir)
    tools_dir = os.path.abspath(tools_dir)
    landrun = os.path.abspath(landrun)
    os.makedirs(work_dir, exist_ok=True)
    lock_f = open(os.path.join(work_dir, "grader.lock"), "w")
    fcntl.flock(lock_f, fcntl.LOCK_EX)
    try:
        Cgroup.sweep()
        Cgroup.sweep_mounts(work_dir)

        item = {
            "id": prepared_item["item"],
            "module": prepared_item["module"],
            "path": prepared_item["path"],
            "sha256": prepared_item["sha256"],
            "anchor": prepared_item.get("anchor"),
        }
        if "traps" in prepared_item:
            item["traps"] = prepared_item["traps"]

        tjson_path = prepared_item["targets_path"]
        harness_build_dir = prepared_item["harness_build_dir"]
        context_path = prepared_item["context_lean_path"]
        orig_lib = os.path.join(project.root, ".lake", "build", "lib", "lean")
        lopts = project.lean_options(item["module"])

        farm = prepare_farm(work_dir, harness_build_dir, project.root, item, project.modules)
        libs = package_libs(project.root)
        toolchain_lib = os.path.join(tc_dir, "lib", "lean")
        elab_read = [farm] + libs
        elab_exec = [tc_dir, tools_dir]
        require_unreachable(elab_read + elab_exec, item, project.root, project.src_dirs)

        context_imports = header(open(context_path, encoding="utf-8").read())[0]["imports"]
        opts = [o for o in lopts if o.startswith("-D")]
        heartbeats = next((int(o.split("=", 1)[1]) for o in opts if o.startswith("-DmaxHeartbeats=")), 200000)
        tstack_kib = next((int(o.split("=", 1)[1]) for o in lopts if o.startswith("--tstack=")), 8192)

        sb_cfg = SandboxConfig(
            landrun=landrun,
            toolchain=tc_dir,
            work=work_dir,
            memory_mib=memory_mib,
            max_procs=max_procs,
            disk_mib=disk_mib,
            max_files=max_files,
            cpu_factor=cpu_factor,
            tstack_kib=tstack_kib,
            archive=project.root,
        )

        def module_exists(m):
            return any(os.path.exists(module_olean(lib, m)) for lib in libs + [toolchain_lib])

        normalized = []
        for entry in candidate_inputs:
            if isinstance(entry, tuple):
                normalized.append(entry)
            elif os.path.isdir(entry):
                for fname in sorted(os.listdir(entry)):
                    if fname.endswith((".lean", ".txt")):
                        fp = os.path.join(entry, fname)
                        normalized.append((os.path.splitext(fname)[0], open(fp, "rb").read(), fname.endswith(".lean")))
            else:
                fname = os.path.basename(entry)
                normalized.append((os.path.splitext(fname)[0], open(entry, "rb").read(), fname.endswith(".lean")))

        os.makedirs(out_dir, exist_ok=True)
        safe_id = re.sub(r"[^A-Za-z0-9_.-]", "_", item["id"])
        batch = "%s-%d" % (safe_id, int(time.time() * 1000))
        grading = os.path.join(work_dir, "grading", batch)
        scratch_root = os.path.join(work_dir, "scratch", batch)
        os.makedirs(grading, exist_ok=True)
        os.makedirs(scratch_root, exist_ok=True)
        original_src = open(os.path.join(project.root, item["path"]), encoding="utf-8").read()
        original_mathlib = metrics.mathlib_imports(original_src)
        version = grader_version()

        records, jobs = {}, []
        for name, raw, is_bare in normalized:
            require(NAME_OK.match(name) is not None, "candidate name not allowed: %s" % name)
            require(name not in records, "two candidates named %s" % name)
            text = raw.decode("utf-8", "replace")
            code, truncated = extract_lean(text, is_bare)
            ok, fcode, detail, imports = admit(code, item["id"], module_exists)
            rec = {
                "item": item["id"],
                "module": item["module"],
                "candidate": name,
                "truncated": truncated,
                "admitted": ok,
                "failure_code": fcode,
                "detail": detail,
                "grader_version": version,
                "response_sha256": sha256_bytes(raw),
                "module_sha256": item["sha256"],
                "lean_sha256": sha256_bytes(code.encode("utf-8")) if code is not None else None,
                "comparator_strict": None,
                "kernel_pass": False,
                "statement_pass": False,
            }
            records[name] = rec
            if ok:
                g = os.path.join(grading, "candidates", name)
                s = os.path.join(scratch_root, name)
                os.makedirs(g, exist_ok=True)
                os.makedirs(s, exist_ok=True)
                with open(os.path.join(g, "Candidate.lean"), "w", encoding="utf-8") as h:
                    h.write(code)
                jobs.append({"name": name, "grading": g, "scratch": s, "imports": imports, "code": code})

        def elaborate(j):
            argv = [
                os.path.join(tools_dir, "rtelab"),
                os.path.join(j["scratch"], "Candidate.lean"),
                CANDIDATE_MODULE,
                os.path.join(j["scratch"], "out"),
            ] + opts + [
                "--tstack=%d" % tstack_kib,
                "--allow-attrs=" + ",".join(sorted(ALLOWED_ATTRS)),
            ]
            env = [
                ("PATH", os.path.join(tc_dir, "bin")),
                ("LEAN_PATH", os.pathsep.join([farm] + libs + [toolchain_lib])),
                ("LEAN_ABORT_ON_PANIC", "1"),
                ("RTELAB_TIMING", "1"),
            ]
            sm = None if keep_scratch else ScratchMount(j["scratch"], disk_mib, max_files)
            try:
                shutil.copy2(os.path.join(j["grading"], "Candidate.lean"), os.path.join(j["scratch"], "Candidate.lean"))
                r = sandboxed(sb_cfg, argv, read=elab_read, read_exec=elab_exec, write=[j["scratch"]],
                              env=env, timeout=timeout)
                if sm is not None and sm.full():
                    r["limit"] = r["limit"] or "disk"
                with open(os.path.join(j["grading"], "rtelab.log"), "w", encoding="utf-8") as h:
                    h.write(r["output"])
                j["elab"] = r
                j["copy_errors"] = []
                j["forbidden"] = None
                if safe_copy(j["scratch"], ["out", "report.json"], os.path.join(j["grading"], "report.json"),
                             256 << 20) is None:
                    try:
                        rep_ = json.load(open(os.path.join(j["grading"], "report.json")))
                        if isinstance(rep_, dict):
                            for field in ("file", "forbidden"):
                                if isinstance(rep_.get(field), str):
                                    rep_[field] = scrub_paths(rep_[field], work_dir, j["scratch"])
                            for msg in rep_.get("messages", []) if isinstance(rep_.get("messages"), list) else []:
                                if isinstance(msg, dict) and isinstance(msg.get("text"), str):
                                    msg["text"] = scrub_paths(msg["text"], work_dir, j["scratch"],
                                                              archive=project.root, toolchain=tc_dir)
                            with open(os.path.join(j["grading"], "report.json"), "w", encoding="utf-8") as h:
                                json.dump(rep_, h, ensure_ascii=True)
                        if isinstance(rep_, dict) and isinstance(rep_.get("forbidden"), str):
                            j["forbidden"] = "%s (line %s)" % (rep_["forbidden"][:200], rep_.get("forbidden_line"))
                    except (ValueError, RecursionError):
                        pass
                else:
                    j["copy_errors"].append("no report")
                if j["forbidden"] is None:
                    err = safe_copy(j["scratch"], ["out", "candidate.ndjson"],
                                    os.path.join(j["grading"], "candidate.ndjson"), 1 << 30)
                    if err:
                        j["copy_errors"].append(err)
                    for part in MODULE_PARTS:
                        safe_copy(j["scratch"], ["out", "Candidate" + part],
                                  os.path.join(j["grading"], "Candidate" + part), 1 << 30)
            finally:
                if sm is not None:
                    sm.close()
            if not keep_scratch:
                shutil.rmtree(j["scratch"], ignore_errors=True)

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs_workers)) as ex:
            list(ex.map(elaborate, jobs))

        checkable = [j for j in jobs if not j["copy_errors"] and not j["elab"]["limit"]
                     and j["elab"]["exit"] == 0 and j["forbidden"] is None]
        shutil.copy2(tjson_path, os.path.join(grading, "targets.json"))
        checks = {}

        def run_check(js, tag, equiv=True):
            out = os.path.join(grading, "checks", "out-%s" % tag)
            os.makedirs(out, exist_ok=True)
            lst = [
                dict({
                    "export": os.path.join(j["grading"], "candidate.ndjson"),
                    "report": os.path.join(j["grading"], "report.json"),
                    "allowed_roots": context_imports + j["imports"][1:],
                    "work_dir": work_dir,
                    "out": os.path.join(out, j["name"] + ".json"),
                }, **({"equiv_dir": os.path.join(out, "equiv-" + j["name"])} if equiv else {}))
                for j in js
            ]
            list_path = os.path.join(grading, "checks", "list-%s.json" % tag)
            with open(list_path, "w", encoding="utf-8") as h:
                json.dump(lst, h)
            argv = [
                os.path.join(tools_dir, "rtcheck"),
                item["module"],
                os.path.join(grading, "targets.json"),
                list_path,
                "--heartbeats", str(heartbeats),
                "--defeq-heartbeats", str(DEFEQ_HEARTBEATS),
                "--equiv-timeout", str(EQUIV_TIMEOUT),
                "--equiv-attempts", str(EQUIV_ATTEMPTS),
                "--equiv-memory", str(equiv_memory_mib(memory_mib)),
                "--tstack", str(tstack_kib),
            ]
            env = [
                ("PATH", os.path.join(tc_dir, "bin")),
                ("LEAN_PATH", os.pathsep.join([orig_lib] + libs + [toolchain_lib])),
                ("LEAN_ABORT_ON_PANIC", "1"),
            ]
            read = [orig_lib] + libs + [grading]
            sm = ScratchMount(out, disk_mib, max_files)
            try:
                r = sandboxed(
                    sb_cfg, argv, read=read, read_exec=[tc_dir, tools_dir], write=[out], env=env,
                    timeout=300 + check_timeout * len(js) + (equiv_check_seconds(len(js)) if equiv else 0),
                )
                for j in js:
                    ed = os.path.join(out, "equiv-" + j["name"])
                    shutil.rmtree(os.path.join(j["grading"], "equiv"), ignore_errors=True)
                    if os.path.isdir(ed) and not os.path.islink(ed):
                        os.makedirs(os.path.join(j["grading"], "equiv"), exist_ok=True)
                        for f in sorted(os.listdir(ed)):
                            if EQUIV_FILE.match(f):
                                safe_copy(ed, [f], os.path.join(j["grading"], "equiv", f), 16 << 20)
                    dst = os.path.join(j["grading"], "check.json")
                    if safe_copy(out, [j["name"] + ".json"], dst, 256 << 20) is None:
                        try:
                            c = json.load(open(dst))
                            if isinstance(c, dict) and isinstance(c.get("error"), str):
                                c["error"] = scrub_paths(c["error"], work_dir, out,
                                                         archive=project.root, toolchain=tc_dir)
                                with open(dst, "w", encoding="utf-8") as h:
                                    json.dump(c, h)
                            if isinstance(c, dict):
                                checks[j["name"]] = c
                        except (ValueError, RecursionError):
                            pass
            finally:
                sm.close()
            with open(os.path.join(grading, "checks", "rtcheck-%s.log" % tag), "w", encoding="utf-8") as h:
                h.write(r["output"])
            return r

        check_runs = []
        if checkable and not check_each:
            r = run_check(checkable, "batch")
            check_runs.append({
                "tag": "batch", "candidates": len(checkable), "exit": r["exit"],
                "limit": r["limit"], "seconds": r["seconds"], "peak_rss_kib": r["peak_rss_kib"],
            })
        for j in checkable:
            if j["name"] not in checks or "error" in checks[j["name"]]:
                checks.pop(j["name"], None)
                r = run_check([j], "one-" + j["name"])
                check_runs.append({
                    "tag": j["name"], "candidates": 1, "exit": r["exit"],
                    "limit": r["limit"], "seconds": r["seconds"], "peak_rss_kib": r["peak_rss_kib"],
                })
            if j["name"] not in checks or "error" in checks[j["name"]]:
                checks.pop(j["name"], None)
                r = run_check([j], "plain-" + j["name"], equiv=False)
                j["equiv_skipped"] = True
                check_runs.append({
                    "tag": j["name"] + " without the proven-equal tier", "candidates": 1,
                    "exit": r["exit"], "limit": r["limit"], "seconds": r["seconds"],
                    "peak_rss_kib": r["peak_rss_kib"],
                })

        for j in jobs:
            rec = records[j["name"]]
            try:
                grade_one(rec, j, checks.get(j["name"]), item, original_src, original_mathlib)
            except Exception as e:  # noqa: BLE001
                for k in ("targets", "kernel_coverage", "full_pass", "statement_coverage",
                          "full_coverage", "s5b_jaccard"):
                    rec.pop(k, None)
                rec["failure_code"] = "E3"
                rec["kernel_pass"] = rec["statement_pass"] = False
                rec["detail"] = "the grader could not read this candidate's outputs: %s" % type(e).__name__

        # Stage 5: Comparator strict check (anchor theorem or project comparator.json theorems)
        strict = None
        if comparator_dir:
            comparator_dir = os.path.abspath(comparator_dir)
            tjson_targets = json.load(open(tjson_path))["targets"]
            if item.get("anchor"):
                anchor_kind = next((t["kind"] for t in tjson_targets if t["name"] == item["anchor"]), None)
                if anchor_kind == "theorem":
                    strict = StrictCheck(sb_cfg, tools_dir, comparator_dir, harness_build_dir,
                                         item, farm, libs, toolchain_lib, check_timeout=check_timeout)
                    for j in jobs:
                        rec = records[j["name"]]
                        anch = next((t for t in rec.get("targets", []) if t["name"] == item["anchor"]), None)
                        if (rec.get("clean_compile") is True and anch and anch.get("elaboration_status") == "clean"
                                and anch.get("candidate") == item["anchor"]
                                and os.path.exists(os.path.join(j["grading"], "Candidate.olean"))):
                            rec["comparator_strict"], seconds = strict.run(j)
                            rec.setdefault("resources", {})["comparator_seconds"] = seconds
            else:
                comp_thms, comp_axioms, comp_chal = project.comparator_theorems_for_module(item["module"])
                if comp_thms and comp_chal:
                    strict = StrictCheck(
                        sb_cfg, tools_dir, comparator_dir, harness_build_dir,
                        item, farm, libs, toolchain_lib,
                        challenge_module=comp_chal,
                        challenge_olean_root=orig_lib,
                        theorem_names=comp_thms,
                        permitted_axioms=comp_axioms,
                        check_timeout=check_timeout,
                    )
                    for j in jobs:
                        rec = records[j["name"]]
                        if (rec.get("clean_compile") is True
                                and os.path.exists(os.path.join(j["grading"], "Candidate.olean"))):
                            rec["comparator_strict"], seconds = strict.run(j)
                            rec.setdefault("resources", {})["comparator_seconds"] = seconds

        if not keep_scratch:
            shutil.rmtree(scratch_root, ignore_errors=True)

        with open(os.path.join(out_dir, "records.jsonl"), "w", encoding="ascii") as g:
            for k in sorted(records):
                try:
                    line = json.dumps(records[k], sort_keys=True, ensure_ascii=True)
                except (TypeError, ValueError, RecursionError):
                    line = json.dumps({
                        "item": item["id"], "candidate": k, "failure_code": "E3",
                        "detail": "the record could not be written",
                    }, sort_keys=True)
                g.write(line + "\n")

        run_meta = {
            "item": item["id"],
            "module": item["module"],
            "batch": batch,
            "grader_version": version,
            "candidates": len(records),
            "elaborated": len(jobs),
            "check_runs": check_runs,
            "heartbeats": heartbeats,
            "defeq_heartbeats": DEFEQ_HEARTBEATS,
            "tstack_kib": tstack_kib,
            "equiv": {
                "attempts": EQUIV_ATTEMPTS,
                "strategies": EQUIV_STRATEGIES,
                "strategy_idle_seconds": EQUIV_TIMEOUT,
                "wall_seconds_per_score": EQUIV_ATTEMPTS * EQUIV_TIMEOUT,
                "memory_mib": equiv_memory_mib(memory_mib),
            },
            "comparator": strict.identity() if strict else None,
            "limits": {
                "elaboration_seconds": timeout,
                "check_seconds_per_candidate": check_timeout,
                "cpu_factor": cpu_factor,
                "memory_mib": memory_mib,
                "tasks": max_procs,
                "disk_mib": disk_mib,
                "files": max_files,
            },
        }
        with open(os.path.join(out_dir, "run.json"), "w", encoding="utf-8") as g:
            json.dump(run_meta, g, indent=2, sort_keys=True)
            g.write("\n")
        return records, run_meta
    finally:
        lock_f.close()
