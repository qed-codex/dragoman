"""Module target extraction, context packs (signatures and chained accounts), and harness files."""

import hashlib
import json
import os
import re
import subprocess

from .lean_lex import header, scrub
from .project import DECL_LINE, IMPORT_LINE, parse_header, require, strip_comments
from .sandbox import SandboxConfig, safe_copy, sandboxed

DERIVING_LINE = re.compile(r"^\s*deriving\b")
ATTRIBUTE_ONLY = re.compile(r"^\s*@\[[^\]]*\]\s*$")
NOTATION_LINE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:scoped(?:\[[^\]]*\])?|local)\s+)?(?:@\[[^\]]*\]\s*)*"
    r"(?:notation3|notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|"
    r"elab|elab_rules|declare_syntax_cat)\b"
)
TYPE_KEYWORDS = ("structure", "inductive", "class", "class inductive")

COMPILED_KIND_OK = {
    "theorem": {"theorem"},
    "lemma": {"theorem"},
    "def": {"def", "opaque"},
    "abbrev": {"def"},
    "instance": {"def", "theorem"},
    "structure": {"inductive"},
    "class": {"inductive", "def"},
    "class inductive": {"inductive"},
    "inductive": {"inductive"},
    "opaque": {"opaque"},
}
GENERATED = ("internal", "reserved", "projection", "aux_recursor", "no_confusion", "matcher")
TEXT_KINDS = {"def", "abbrev", "instance", "structure", "class", "inductive", "opaque"}
DECOYS = 3
OPEN_BRACKETS = "([{⟨⦃"
CLOSE_BRACKETS = ")]}⟩⦄"


def package_libs(project_root):
    base = os.path.join(project_root, ".lake", "packages")
    if not os.path.isdir(base):
        return []
    out = []
    for p in sorted(os.listdir(base)):
        cand = os.path.join(base, p, ".lake", "build", "lib", "lean")
        if os.path.isdir(cand):
            out.append(cand)
    return out


def project_lean_paths(project_root, tc_dir):
    orig = os.path.join(project_root, ".lake", "build", "lib", "lean")
    tc_lib = os.path.join(tc_dir, "lib", "lean")
    return [orig] + package_libs(project_root) + [tc_lib]


def _strip_leading_attrs_inline(s):
    """Strip any leading `@[...]` blocks (supporting nested brackets) from a single comment-free line."""
    i = 0
    n = len(s)
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if s.startswith("@[", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if s[i] == "[":
                    depth += 1
                elif s[i] == "]":
                    depth -= 1
                i += 1
            if depth > 0:
                return None  # multi-line @[ continues on next line
        else:
            break
    return s[i:]


def _advance_to_decl(src_lines, start_line):
    """Advance from 1-based `start_line` past docstrings, comments, and single/multi-line `@[...]` attributes.
    Returns `(keyword_line_1based, cleaned_line_without_comments_or_leading_attrs)`."""
    idx = max(0, start_line - 1)
    c_depth = 0
    attr_depth = 0
    while idx < len(src_lines):
        s, c_depth = strip_comments(src_lines[idx], c_depth)
        if attr_depth > 0:
            j = 0
            while j < len(s) and attr_depth > 0:
                if s[j] == "[":
                    attr_depth += 1
                elif s[j] == "]":
                    attr_depth -= 1
                j += 1
            if attr_depth > 0:
                idx += 1
                continue
            s = s[j:]
        if c_depth > 0 and not s.strip():
            idx += 1
            continue
        if not s.strip():
            idx += 1
            continue
        rem = _strip_leading_attrs_inline(s)
        if rem is None:
            # Count open bracket depth from the unclosed @[
            pos = s.find("@[")
            attr_depth = 0
            for ch in s[pos + 1:]:
                if ch == "[":
                    attr_depth += 1
                elif ch == "]":
                    attr_depth -= 1
            idx += 1
            continue
        if not rem.strip():
            idx += 1
            continue
        return idx + 1, rem
    last = src_lines[min(start_line - 1, len(src_lines) - 1)] if src_lines else ""
    return start_line, last


def extract_targets(rows, src_lines):
    """Split one module's constants into targets and private declarations."""
    targets, private, problems, derived = [], [], [], []
    for r in rows:
        user = r.get("user_name", r["name"])
        internal = any(c.startswith("_") for c in user.split(".")) if r["private"] else r["internal"]
        if (internal or any(r[g] for g in GENERATED if g != "internal")
                or r["kind"] in ("ctor", "rec") or not r["has_range"]):
            continue
        line_no, line_text = _advance_to_decl(src_lines, r["line"]) if r["line"] >= 1 else (r["line"], "")
        if DERIVING_LINE.match(line_text):
            derived.append({"name": r["name"], "line": r["line"], "why": "deriving"})
            continue
        if NOTATION_LINE.match(line_text):
            derived.append({"name": r["name"], "line": r["line"], "why": "notation or syntax command"})
            continue
        m = DECL_LINE.match(line_text)
        if not m:
            problems.append("no declaration keyword on line %d for %s" % (r["line"], r["name"]))
            continue
        keyword, declared = " ".join(m.group(1).split()), m.group(2).rstrip(".")
        u_clean = user.replace("«", "").replace("»", "")
        d_clean = declared.replace("«", "").replace("»", "")
        named_here = bool(d_clean) and (
            u_clean == d_clean or u_clean.endswith("." + d_clean)
            or (d_clean.startswith("_root_.") and u_clean == d_clean[len("_root_."):])
        )
        if not named_here:
            parts = u_clean.split(".")
            helper_of_instance = len(parts) > 1 and parts[-2].startswith("inst")
            if keyword in TYPE_KEYWORDS and (r["instance"] or helper_of_instance):
                derived.append({"name": r["name"], "line": r["line"], "why": "generated with the type"})
                continue
            is_ext_gen = (
                (keyword in TYPE_KEYWORDS and (
                    u_clean == d_clean + ".ext" or u_clean.endswith("." + d_clean + ".ext")
                    or u_clean == d_clean + ".ext_iff" or u_clean.endswith("." + d_clean + ".ext_iff")
                ))
                or ((d_clean == "ext" or d_clean.endswith(".ext")) and u_clean.endswith(".ext_iff"))
            )
            if is_ext_gen:
                derived.append({"name": r["name"], "line": r["line"], "why": "generated by @[ext]"})
                continue
            span_hdr = " ".join(src_lines[max(0, r["line"] - 1):line_no])
            is_local_inst = (
                keyword == "instance" and not d_clean and not r["instance"]
                and bool(re.search(r"\blocal\b", span_hdr))
            )
            if not ((keyword == "instance" and not d_clean and r["instance"]) or is_local_inst):
                problems.append("line %d declares %s, not %s" % (r["line"], declared or "(no name)", user))
                continue
        else:
            is_local_inst = False
        if r["kind"] not in COMPILED_KIND_OK[keyword]:
            problems.append("%s: keyword %s but compiled kind %s" % (r["name"], keyword, r["kind"]))
        kind = {"lemma": "theorem", "class inductive": "class"}.get(keyword, keyword)
        entry = {
            "name": r["name"],
            "user_name": user,
            "kind": kind,
            "compiled_kind": r["kind"],
            "line": r["line"],
            "keyword_line": line_no,
            "column": r["column"],
            "end_line": r.get("end_line"),
            "end_column": r.get("end_column"),
            "level_params": r["level_params"],
        }
        if "signature" in r:
            entry["signature"] = r["signature"]
        (private if (r["private"] or is_local_inst) else targets).append(entry)

    claimed = {t["keyword_line"] for t in targets} | {p["keyword_line"] for p in private}
    # Ignore comment-only lines while preserving exact 1-based line numbers.
    c_depth = 0
    a_depth = 0
    for n, raw_ln in enumerate(src_lines, start=1):
        sline, c_depth = strip_comments(raw_ln, c_depth)
        if a_depth > 0:
            j = 0
            while j < len(sline) and a_depth > 0:
                if sline[j] == "[":
                    a_depth += 1
                elif sline[j] == "]":
                    a_depth -= 1
                j += 1
            if a_depth > 0:
                continue
            sline = sline[j:]
        rem_ln = _strip_leading_attrs_inline(sline)
        if rem_ln is None:
            pos = sline.find("@[")
            a_depth = 0
            for ch in sline[pos + 1:]:
                if ch == "[":
                    a_depth += 1
                elif ch == "]":
                    a_depth -= 1
            continue
        if DECL_LINE.match(rem_ln) and n not in claimed:
            problems.append(
                "source line %d declares something that is neither a target nor private: %s"
                % (n, src_lines[n - 1].strip()[:120])
            )
    return targets, private, problems, derived


def pack_selection(decls, used_names, decoys=DECOYS):
    used = [i for i, d in enumerate(decls) if d["name"] in used_names]
    if not used:
        return []
    rest = sorted((i for i in range(len(decls)) if i not in set(used)),
                  key=lambda i: (min(abs(i - j) for j in used), i))
    return sorted(set(used) | set(rest[:decoys * len(used)]))


def tokens(text):
    import tiktoken
    return len(tiktoken.get_encoding("o200k_base").encode(text))


def strip_source(text):
    """Module text without its import header, comments or docstrings."""
    out = []
    in_header = True
    for line in scrub(text).split("\n"):
        line = line.rstrip()
        if in_header:
            s = line.strip()
            if not s or s in ("module", "prelude") or IMPORT_LINE.match(s):
                continue
            in_header = False
        out.append(line)
    while out and not out[-1]:
        out.pop()
    return ("\n".join(out) + "\n") if out else ""


def slice_text(lines, line, col, end_line, end_col):
    if line == end_line:
        return lines[line - 1][col:end_col]
    parts = [lines[line - 1][col:]] + lines[line:end_line - 1] + [lines[end_line - 1][:end_col]]
    return "\n".join(parts)


def proof_start(text):
    """Exact character offset in `text` where a declaration's proof begins,
    skipping line comments, nested block comments, strings, char literals, and «...»."""
    depth = 0
    block_comment = 0
    i = 0
    n = len(text)
    while i < n:
        if block_comment > 0:
            if text.startswith("/-", i):
                block_comment += 1
                i += 2
            elif text.startswith("-/", i):
                block_comment -= 1
                i += 2
            else:
                i += 1
            continue
        if text.startswith("/-", i):
            block_comment = 1
            i += 2
            continue
        if text.startswith("--", i):
            nl = text.find("\n", i + 2)
            if nl == -1:
                break
            i = nl + 1
            continue
        c = text[i]
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if c == "'" and i + 2 < n and (text[i + 2] == "'" or (text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'")):
            i += 4 if text[i + 1] == "\\" else 3
            continue
        if c == "«":
            end_g = text.find("»", i + 1)
            i = (end_g + 1) if end_g != -1 else n
            continue
        if c in OPEN_BRACKETS:
            depth += 1
        elif c in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            if text.startswith(":=", i):
                return i
            if (text.startswith("where", i)
                    and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'»"))
                    and (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] in "_'«"))):
                return i
            if c == "|" and text[:i].rsplit("\n", 1)[-1].strip() == "":
                return i
        i += 1
    return None


def challenge_text(src, decls):
    """Module source with the proof of every theorem-kind declaration replaced by ':= sorry'."""
    lines = src.split("\n")
    edits = []
    for d in decls:
        if d["compiled_kind"] != "theorem":
            continue
        text = slice_text(lines, d["line"], d["column"], d["end_line"], d["end_column"])
        k = proof_start(text)
        require(k is not None, "no proof found for %s" % d["name"])
        edits.append((d, k, text))
    for d, k, text in sorted(edits, key=lambda e: (e[0]["line"], e[0]["column"]), reverse=True):
        new = text[:k].rstrip() + " := sorry"
        before = "\n".join(lines[:d["line"] - 1] + [lines[d["line"] - 1][:d["column"]]])
        after = "\n".join([lines[d["end_line"] - 1][d["end_column"]:]] + lines[d["end_line"]:])
        lines = (before + new + after).split("\n")
    return "\n".join(lines)


def run_listdecls(project, tc_dir, listdecls_bin, modules, extra_flags=(), *,
                  landrun=None, work_dir=None, owners_filter=None, batch_size=80, jobs=2):
    import concurrent.futures
    if not modules:
        return []
    lpaths = project_lean_paths(project.root, tc_dir)
    owners_dir = None
    owners_flag = []
    if owners_filter is not None:
        base_w = os.path.abspath(work_dir or "/tmp")
        owners_dir = os.path.join(base_w, "listdecls-owners")
        os.makedirs(owners_dir, exist_ok=True)
        owners_path = os.path.join(owners_dir, "owners.txt")
        with open(owners_path, "w", encoding="utf-8") as f:
            for m in sorted(owners_filter):
                f.write(m + "\n")
        owners_flag = ["--owners-file=" + owners_path]

    by_lib = {}
    for m in modules:
        lname = (project.library_of(m) or {}).get("name", "")
        by_lib.setdefault(lname, []).append(m)
    chunks = []
    for lname in sorted(by_lib):
        lmods = by_lib[lname]
        for i in range(0, len(lmods), batch_size):
            chunks.append(list(lmods[i:i + batch_size]))

    def exec_chunk(tag, chunk):
        argv = [os.path.abspath(listdecls_bin)] + list(extra_flags) + owners_flag + chunk
        if landrun and work_dir:
            tmp_out = os.path.join(os.path.abspath(work_dir), "scratch-listdecls", tag)
            os.makedirs(tmp_out, exist_ok=True)
            sb = SandboxConfig(
                landrun=os.path.abspath(landrun),
                toolchain=os.path.abspath(tc_dir),
                work=os.path.abspath(work_dir),
                memory_mib=12288,
                archive=project.root,
            )
            read_dirs = [l for l in lpaths if os.path.isdir(l)]
            if owners_dir:
                read_dirs.append(owners_dir)
            streamed = []
            res = sandboxed(
                sb,
                argv,
                read=read_dirs,
                read_exec=[os.path.abspath(tc_dir), os.path.dirname(os.path.abspath(listdecls_bin))],
                write=[tmp_out],
                env=[("PATH", os.path.join(tc_dir, "bin")), ("LEAN_PATH", os.pathsep.join(lpaths))],
                timeout=1800,
                on_line=lambda ln: streamed.append(ln) if ln.lstrip().startswith("{") else None,
            )
            if res["exit"] != 0 and len(chunk) > 1 and "environment already contains" in res["output"]:
                mid = len(chunk) // 2
                return exec_chunk(tag + "a", chunk[:mid]) + exec_chunk(tag + "b", chunk[mid:])
            require(res["exit"] == 0 and not res["limit"],
                    "sandboxed listdecls failed (exit=%s, limit=%s): %s" % (res["exit"], res["limit"], res["output"][-1500:]))
            return [json.loads(ln) for ln in streamed]
        env = dict(os.environ)
        env["PATH"] = os.path.join(tc_dir, "bin") + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = os.pathsep.join(lpaths)
        proc = subprocess.run(argv, cwd=project.root, env=env, capture_output=True, text=True)
        if proc.returncode != 0 and len(chunk) > 1 and "environment already contains" in proc.stderr:
            mid = len(chunk) // 2
            return exec_chunk(tag + "a", chunk[:mid]) + exec_chunk(tag + "b", chunk[mid:])
        require(proc.returncode == 0, "listdecls failed: %s" % proc.stderr[-2000:])
        return [json.loads(line) for line in proc.stdout.splitlines() if line.strip().startswith("{")]

    def run_one(idx_chunk):
        idx, chunk = idx_chunk
        return exec_chunk("c%d" % idx, chunk)

    all_rows = []
    if len(chunks) <= 1 or jobs <= 1:
        for item in enumerate(chunks):
            all_rows.extend(run_one(item))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for part in ex.map(run_one, enumerate(chunks)):
                all_rows.extend(part)
    return all_rows

def compile_harness_lean(project, tc_dir, build_dir, harness_root, module_name, src_path, options_of, *,
                         landrun=None, work_dir=None):
    rel = module_name.replace(".", "/")
    lpaths = project_lean_paths(project.root, tc_dir)
    lopts = project.lean_options(options_of)
    tstack = next((int(o.split("=", 1)[1]) for o in lopts if o.startswith("--tstack=")), 8192)

    if landrun and work_dir:
        tmp_w = os.path.join(work_dir, "scratch-harness", rel)
        os.makedirs(tmp_w, exist_ok=True)
        out_o = os.path.join(tmp_w, "out.olean")
        out_i = os.path.join(tmp_w, "out.ilean")
        cmd = [os.path.join(tc_dir, "bin", "lean")] + lopts + [
            "--root=" + os.path.abspath(harness_root),
            os.path.abspath(src_path),
            "-o", out_o,
            "-i", out_i,
        ]
        sb = SandboxConfig(
            landrun=os.path.abspath(landrun),
            toolchain=os.path.abspath(tc_dir),
            work=os.path.abspath(work_dir),
            memory_mib=8192,
            tstack_kib=tstack,
            archive=project.root,
        )
        all_lp = [os.path.join(build_dir, "lib", "lean")] + lpaths
        read_dirs = [d for d in [os.path.abspath(harness_root)] + all_lp if os.path.isdir(d)]
        res = sandboxed(
            sb,
            cmd,
            read=read_dirs,
            read_exec=[os.path.abspath(tc_dir)],
            write=[tmp_w],
            env=[("PATH", os.path.join(tc_dir, "bin")), ("LEAN_PATH", os.pathsep.join(all_lp))],
            timeout=1200,
        )
        dst_o = os.path.join(build_dir, "lib", "lean", rel + ".olean")
        dst_i = os.path.join(build_dir, "lib", "lean", rel + ".ilean")
        os.makedirs(os.path.dirname(dst_o), exist_ok=True)
        if res["exit"] == 0 and not res["limit"]:
            for part in (".olean", ".olean.server", ".olean.private", ".ir", ".ilean"):
                if os.path.exists(os.path.join(tmp_w, "out" + part)):
                    safe_copy(tmp_w, ["out" + part], os.path.join(build_dir, "lib", "lean", rel + part), 1 << 30)
        lines = res["output"].strip().splitlines()
        return {
            "exit_code": res["exit"] if not res["limit"] else -1,
            "errors": [m for m in lines if ": error" in m][:20],
            "warnings": sum(1 for m in lines if ": warning" in m),
        }

    olean = os.path.join(build_dir, "lib", "lean", rel + ".olean")
    ilean = os.path.join(build_dir, "lib", "lean", rel + ".ilean")
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    env = dict(os.environ)
    env["PATH"] = os.path.join(tc_dir, "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join([os.path.join(build_dir, "lib", "lean")] + lpaths)
    cmd = ["lean"] + lopts + ["--root=" + os.path.abspath(harness_root), os.path.abspath(src_path),
                              "-o", olean, "-i", ilean]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    lines = (proc.stdout + proc.stderr).strip().splitlines()
    return {
        "exit_code": proc.returncode,
        "errors": [m for m in lines if ": error" in m][:20],
        "warnings": sum(1 for m in lines if ": warning" in m),
    }


def build_chained_accounts_context(imported_modules, account_lookup):
    """Build {CONTEXT} from verified English accounts of imported project modules (design section 5)."""
    blocks = []
    imported_hashes = {}
    for mod in sorted(imported_modules):
        text = account_lookup.get(mod)
        require(text is not None, "missing verified account for imported module %s in chained mode" % mod)
        sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
        imported_hashes[mod] = sha
        blocks.append((mod, text.rstrip() + "\n"))
    if not blocks:
        return "", {}
    rendered = "\n".join(
        "--- Imported module %d of %d: %s ---\n\n%s" % (k + 1, len(blocks), mod, body)
        for k, (mod, body) in enumerate(blocks)
    )
    return rendered, imported_hashes


def prepare_modules(project, tc_dir, tools_dir, work_dir, modules, *,
                    item_ids=None, anchors=None, expected_counts=None,
                    landrun=None, out_dir=None, compile_context=True, compile_challenge=True):
    """Extract targets, build inputs (source, declarations, context), and compile Context/Challenge Lean files.

    `modules`: list of project module names.
    `item_ids`: optional dict {module: item_id} (e.g. {'Formalism.StatementE': 'M06'}); defaults to identity {m: m}.
    """
    item_ids = item_ids or {m: m for m in modules}
    anchors = anchors or {}
    expected_counts = expected_counts or {}
    for m in modules:
        require(m in project.modules, "unknown project module %s" % m)
        require(os.path.exists(project.olean_path(m)), "module %s is not built yet" % m)

    listdecls_bin = os.path.join(tools_dir, "listdecls")
    rows = run_listdecls(project, tc_dir, listdecls_bin, modules, ["--uses"],
                         landrun=landrun, work_dir=work_dir, owners_filter=project.modules)

    owners_of = {}
    for m in modules:
        owners = set()
        for r in rows:
            if r["module"] != m:
                continue
            for _, owner in r.get("uses", ()):
                if owner in project.modules and owner != m:
                    owners.add(owner)
        owners_of[m] = sorted(owners)
    all_owners = sorted({o for v in owners_of.values() for o in v})

    owner_rows = (run_listdecls(project, tc_dir, listdecls_bin, all_owners, ["--signatures"],
                                landrun=landrun, work_dir=work_dir)
                  if all_owners else [])
    owner_targets = {}
    for o in all_owners:
        src_lines = open(os.path.join(project.root, project.modules[o]), encoding="utf-8").read().split("\n")
        t, _, problems, _ = extract_targets([r for r in owner_rows if r["module"] == o], src_lines)
        require(not problems, "owner %s target extraction problems: %s" % (o, problems[:3]))
        owner_targets[o] = (t, src_lines)

    prep_root = os.path.abspath(out_dir or os.path.join(work_dir, "prepared"))
    harness_root = os.path.join(prep_root, "harness")
    harness_build = os.path.join(work_dir, "harness-build")
    os.makedirs(os.path.join(prep_root, "decls"), exist_ok=True)
    os.makedirs(os.path.join(prep_root, "targets"), exist_ok=True)
    os.makedirs(os.path.join(prep_root, "inputs"), exist_ok=True)

    prepared = {}
    for m in modules:
        iid = item_ids[m]
        rel_id = iid.replace(".", os.sep)
        mine = [r for r in rows if r["module"] == m]

        decl_file = os.path.join(prep_root, "decls", rel_id + ".jsonl")
        os.makedirs(os.path.dirname(decl_file), exist_ok=True)
        with open(decl_file, "w", encoding="utf-8") as f:
            for r in mine:
                f.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")

        src_path = os.path.join(project.root, project.modules[m])
        raw_bytes = open(src_path, "rb").read()
        src_sha256 = hashlib.sha256(raw_bytes).hexdigest()
        src = raw_bytes.decode("utf-8")
        src_lines = src.split("\n")
        targets, private, problems, derived = extract_targets(mine, src_lines)
        for idx, t in enumerate(targets, start=1):
            t["label"] = "D%d" % idx

        checks = {"no_problems": not problems}
        if m in anchors and anchors[m]:
            checks["anchor_is_a_target"] = any(t["name"] == anchors[m] for t in targets)
        if m in expected_counts:
            exp = expected_counts[m]
            checks["public_declarations"] = len(targets) == exp["public_declarations"]
            checks["private_declarations"] = len(private) == exp["private_declarations"]
        require(all(checks.values()), "target checks failed for %s (%s): %s / %s" % (iid, m, checks, problems[:5]))

        tjson = {
            "item": iid,
            "module": m,
            "path": project.modules[m],
            "sha256": src_sha256,
            "anchor": anchors.get(m),
            "targets": targets,
            "private": private,
            "generated": derived,
            "problems": problems,
            "checks": checks,
        }
        if m in expected_counts:
            tjson["expected"] = expected_counts[m]
        tjson_path = os.path.join(prep_root, "targets", rel_id + ".json")
        os.makedirs(os.path.dirname(tjson_path), exist_ok=True)
        with open(tjson_path, "w", encoding="utf-8") as f:
            json.dump(tjson, f, indent=2, sort_keys=True, ensure_ascii=False)
            f.write("\n")

        # Inputs: source.txt, declarations.txt, context.txt
        source_txt = strip_source(src)
        declarations_txt = "".join("%s. %s (%s)\n" % (t["label"], t["name"], t["kind"]) for t in targets)

        used = set()
        names_by_owner = {o: {t["name"] for t in owner_targets[o][0]} for o in owners_of[m]}
        owners_used = set()
        used_by_owner = {}
        for r in mine:
            for name, owner in r.get("uses", ()):
                if owner in names_by_owner:
                    n = name
                    while n and n not in names_by_owner[owner]:
                        n = n.rsplit(".", 1)[0] if "." in n else ""
                    if n:
                        used.add(n)
                        owners_used.add(owner)
                        used_by_owner.setdefault(owner, set()).add(n)
        pack_owners = sorted(owners_used)
        blocks = []
        listed = 0
        for o in sorted(pack_owners, key=lambda o: owner_targets[o][0][0]["name"]):
            odecls, osrc_lines = owner_targets[o]
            entries = []
            keep = pack_selection(odecls, used_by_owner[o])
            listed += len(keep)
            for d in (odecls[i] for i in keep):
                entry = "`%s` (%s)\nSignature:\n%s\n" % (d["name"], d["kind"], d.get("signature", "").rstrip())
                if d["kind"] in TEXT_KINDS:
                    entry += "As written:\n%s\n" % slice_text(
                        osrc_lines, d["line"], d["column"], d["end_line"], d["end_column"]
                    ).rstrip()
                entries.append(entry)
            blocks.append("\n".join(entries))
        context_txt = ""
        if blocks:
            context_txt = "\n".join(
                "--- File %d of %d ---\n\n%s" % (k + 1, len(blocks), b) for k, b in enumerate(blocks)
            )

        in_dir = os.path.join(prep_root, "inputs", rel_id)
        os.makedirs(in_dir, exist_ok=True)
        for fname, txt in (("source.txt", source_txt), ("declarations.txt", declarations_txt), ("context.txt", context_txt)):
            with open(os.path.join(in_dir, fname), "w", encoding="utf-8") as f:
                f.write(txt)

        inputs_summary = {
            "owning_files": len(pack_owners),
            "files_referenced_without_a_public_declaration": len(owners_of[m]) - len(pack_owners),
            "used_declarations": len(used),
            "decoys_per_used_declaration": DECOYS,
            "pack_declarations": listed,
            "owning_files_declarations": sum(len(owner_targets[o][0]) for o in pack_owners),
            "sizes": {
                k: {"bytes": len(txt.encode("utf-8")), "characters": len(txt), "tokens_o200k_base": tokens(txt)}
                for k, txt in (("source", source_txt), ("declarations", declarations_txt), ("context", context_txt))
            },
        }

        # Context & Challenge Lean files
        _, header_imports = parse_header(src)
        project_imports = [imp for imp in header_imports if imp in project.modules]

        src_hdr_info, _, _ = header(src)
        ctx_mod = "RoundTrip.Context.%s" % iid
        ctx_path = os.path.join(harness_root, "RoundTrip", "Context", rel_id + ".lean")
        os.makedirs(os.path.dirname(ctx_path), exist_ok=True)
        with open(ctx_path, "w", encoding="utf-8") as f:
            if src_hdr_info.get("module"):
                f.write("module\n\n" + "".join("public import %s\n" % imp for imp in project_imports))
            else:
                f.write("".join("import %s\n" % imp for imp in project_imports))
        ctx_build = None
        if compile_context:
            ctx_build = compile_harness_lean(project, tc_dir, harness_build, harness_root, ctx_mod, ctx_path, m,
                                             landrun=landrun, work_dir=work_dir)
            require(ctx_build["exit_code"] == 0, "context file failed to compile for %s: %s" % (iid, ctx_build["errors"]))

        chal_build = None
        stubbed = 0
        chal_path = os.path.join(harness_root, "RoundTrip", "Challenge", rel_id + ".lean")
        if compile_challenge:
            chal_mod = "RoundTrip.Challenge.%s" % iid
            os.makedirs(os.path.dirname(chal_path), exist_ok=True)
            all_decls = targets + private
            stubbed = sum(1 for d in all_decls if d["compiled_kind"] == "theorem")
            with open(chal_path, "w", encoding="utf-8") as f:
                f.write(challenge_text(src, all_decls))
            chal_build = compile_harness_lean(project, tc_dir, harness_build, harness_root, chal_mod, chal_path, m,
                                              landrun=landrun, work_dir=work_dir)
            require(chal_build["exit_code"] == 0,
                    "challenge file failed to compile for %s: %s" % (iid, chal_build["errors"]))

        harness_summary = {
            "project_imports": len(project_imports),
            "lean_options": project.lean_options(m),
            "theorem_proofs_replaced": stubbed,
            "context_file_build": ctx_build,
            "challenge_file_build": chal_build,
        }

        prepared[iid] = {
            "item": iid,
            "module": m,
            "path": project.modules[m],
            "sha256": src_sha256,
            "anchor": anchors.get(m),
            "targets_path": tjson_path,
            "inputs_dir": in_dir,
            "context_lean_path": ctx_path,
            "challenge_lean_path": chal_path if compile_challenge else None,
            "harness_build_dir": harness_build,
            "project_imports": project_imports,
            "targets_count": len(targets),
            "private_count": len(private),
            "inputs_summary": inputs_summary,
            "harness_summary": harness_summary,
        }

    with open(os.path.join(prep_root, "inputs.json"), "w", encoding="utf-8") as f:
        json.dump({k: v["inputs_summary"] for k, v in prepared.items()}, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(prep_root, "harness-files.json"), "w", encoding="utf-8") as f:
        json.dump({k: v["harness_summary"] for k, v in prepared.items()}, f, indent=2, sort_keys=True)
        f.write("\n")
    return prepared
