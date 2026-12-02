"""Project discovery: toolchain, Lake libraries, modules, imports, Palomar metadata, and focus closures."""

import hashlib
import heapq
import json
import os
import re
import subprocess
import sys
import tomllib

IMPORT_LINE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")

DECL_LINE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public|scoped|local|meta)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class\s+inductive|class|instance|inductive|opaque)\b\s*"
    r"([^\s:({\[]*)")

KIND_OF_KEYWORD = {
    "theorem": "theorem",
    "lemma": "theorem",
    "def": "def",
    "abbrev": "abbrev",
    "class inductive": "class",
    "structure": "structure",
    "class": "class",
    "instance": "instance",
    "inductive": "inductive",
    "opaque": "opaque",
}

VERSION_RE = re.compile(r"(?:^|:)v?(\d+)\.(\d+)\.(\d+)(?:-([A-Za-z0-9._-]+))?\s*$")
SKIP_DIRS = {".git", ".lake", "build", "__pycache__", ".venv", "node_modules"}


class ProjectError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        print("check failed: %s" % message, file=sys.stderr)
        raise ProjectError(message)


def parse_lean_version(toolchain_str):
    s = toolchain_str.strip()
    m = VERSION_RE.search(s)
    require(m is not None, "unsupported lean-toolchain format: %s" % s)
    major, minor, patch = int(m.group(1)), int(m.group(2)), int(m.group(3))
    suffix = m.group(4)
    require((major, minor) >= (4, 32), "Lean >= v4.32.0 required, got %s" % s)
    tag = "v%d.%d.%d%s" % (major, minor, patch, ("-" + suffix) if suffix else "")
    full = s if ":" in s else "leanprover/lean4:%s" % tag
    return {"raw": s, "full": full, "tag": tag, "tuple": (major, minor, patch, suffix or "")}


def strip_comments(line, depth):
    """Remove comments from one line. depth is the block-comment nesting depth."""
    out = []
    i = 0
    while i < len(line):
        if depth > 0:
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif line.startswith("/-", i):
            depth += 1
            i += 2
        elif line.startswith("--", i):
            break
        else:
            out.append(line[i])
            i += 1
    return "".join(out), depth


def parse_header(text):
    """Imports of a Lean file, read from its header only.
    Returns (import lines, imported module names)."""
    lines = 0
    names = []
    depth = 0
    for raw in text.splitlines():
        line, depth = strip_comments(raw, depth)
        s = line.strip()
        if not s:
            continue
        if s in ("module", "prelude"):
            continue
        m = IMPORT_LINE.match(s)
        if not m:
            break
        lines += 1
        names.extend(m.group(1).split())
    return lines, names


def closure(graph, roots):
    """Project modules reachable from roots through imports. A root is
    included only if it is reachable from another root."""
    seen = set()
    stack = []
    for r in roots:
        stack.extend(graph.get(r, ()))
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(graph.get(m, ()))
    return seen


def topo_order(graph, modules=None):
    """Topological order where imported dependencies come BEFORE modules that import them."""
    wanted = set(modules) if modules is not None else set(graph)
    indeg = {m: 0 for m in wanted}
    dependents = {m: [] for m in wanted}
    for m in wanted:
        deps = [d for d in graph.get(m, ()) if d in wanted and d != m]
        indeg[m] = len(deps)
        for d in deps:
            dependents[d].append(m)
    for m in dependents:
        dependents[m].sort()
    heap = [m for m, deg in indeg.items() if deg == 0]
    heapq.heapify(heap)
    order = []
    while heap:
        u = heapq.heappop(heap)
        order.append(u)
        for v in dependents[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                heapq.heappush(heap, v)
    require(len(order) == len(wanted), "import cycle detected among modules")
    return order


def find_declaration_lines(lines, full_name):
    """1-based lines that declare full_name, with the keyword's kind."""
    hits = []
    for n, raw in enumerate(lines, start=1):
        m = DECL_LINE.match(raw)
        if not m:
            continue
        declared = m.group(2).rstrip(".")
        if declared == full_name or full_name.endswith("." + declared):
            hits.append((n, KIND_OF_KEYWORD[" ".join(m.group(1).split())]))
    return hits


def flatten(prefix, value, out):
    if isinstance(value, dict):
        for k, v in value.items():
            flatten(prefix + [k], v, out)
    else:
        out[".".join(prefix)] = value


def glob_matches(g, module):
    """Lake's module globs: `A.+` is A's strict submodules, `A.*` is A and
    all its submodules, a plain name is that module only."""
    if g.endswith(".+"):
        return module.startswith(g[:-2] + ".")
    if g.endswith(".*"):
        return module == g[:-2] or module.startswith(g[:-2] + ".")
    return module == g


def _lib_matches_module(lib, module):
    roots = lib.get("roots", [lib["name"]])
    globs = lib.get("globs", roots)
    return (any(module == r or module.startswith(r + ".") for r in roots)
            or any(glob_matches(g, module) for g in globs))


def _parse_lakefile_lean(text, pkg_name_fallback):
    """Best-effort static reader for lakefile.lean when lakefile.toml is absent."""
    clean_lines = []
    depth = 0
    for raw in text.splitlines():
        s, depth = strip_comments(raw, depth)
        clean_lines.append(s)
    clean = "\n".join(clean_lines)
    pkg_m = re.search(r"\bpackage\s+(?:«([^»]+)»|([A-Za-z0-9_.-]+))", clean)
    pkg_name = (pkg_m.group(1) or pkg_m.group(2)) if pkg_m else pkg_name_fallback
    pkg_src_m = re.search(r"\bpackage\b[\s\S]*?\bsrcDir\s*:=\s*\"([^\"]+)\"", clean)
    pkg_src = pkg_src_m.group(1) if pkg_src_m else "."
    libs = []
    for m in re.finditer(r"(?:@\[[^\]]*\]\s*)*lean_lib\s+(?:«([^»]+)»|([A-Za-z0-9_.-]+))([^\n]*(?:\n[ \t]+[^\n]+)*)", clean):
        lname = m.group(1) or m.group(2)
        body = m.group(3) or ""
        s_m = re.search(r"\bsrcDir\s*:=\s*\"([^\"]+)\"", body)
        r_m = re.search(r"\broots\s*:=\s*#\[([^\]]*)\]", body)
        roots = [x.strip().lstrip("`") for x in r_m.group(1).split(",") if x.strip()] if r_m else [lname]
        lib = {"name": lname, "roots": roots}
        if s_m:
            lib["srcDir"] = s_m.group(1)
        libs.append(lib)
    if not libs:
        libs = [{"name": pkg_name, "roots": [pkg_name]}]
    opts = {}
    if "pp.unicode.fun" in clean and "true" in clean:
        opts["pp.unicode.fun"] = True
    if "autoImplicit" in clean and "false" in clean:
        opts["autoImplicit"] = False
    if "relaxedAutoImplicit" in clean and "false" in clean:
        opts["relaxedAutoImplicit"] = False
    return {"name": pkg_name, "srcDir": pkg_src, "leanOptions": opts, "lean_lib": libs}


def _parse_formalization_yaml(path):
    """Lightweight reader for Palomar formalization.yaml without external C deps."""
    text = open(path, encoding="utf-8").read()
    try:
        import yaml  # type: ignore
        data = yaml.safe_load(text)
        if isinstance(data, dict):
            return data
    except ImportError:
        pass
    decls = re.findall(r"^\s*-\s*declaration:\s*(\S+)", text, flags=re.M)
    lic_m = re.search(r"^\s*license:\s*(\S+)", text, flags=re.M)
    ns_m = re.search(r"^\s*namespace:\s*(\S+)", text, flags=re.M)
    return {
        "license": lic_m.group(1) if lic_m else None,
        "alignment": {"namespace": ns_m.group(1) if ns_m else None},
        "status": {"main_results": [{"declaration": d} for d in decls]},
    }


def clone_project(url, commit, dest):
    dest = os.path.abspath(dest)
    if os.path.exists(os.path.join(dest, ".git")):
        head = subprocess.run(["git", "-C", dest, "rev-parse", "HEAD"], check=True,
                              capture_output=True, text=True).stdout.strip()
        if commit and head == commit:
            return dest
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    subprocess.run(["git", "init", "-q", dest], check=True)
    subprocess.run(["git", "-C", dest, "remote", "add", "origin", url], check=False, capture_output=True)
    subprocess.run(["git", "-C", dest, "remote", "set-url", "origin", url], check=True)
    target = commit or "HEAD"
    subprocess.run(["git", "-C", dest, "fetch", "--depth", "1", "origin", target], check=True)
    subprocess.run(["git", "-C", dest, "checkout", "-q", "FETCH_HEAD"], check=True)
    if commit:
        head = subprocess.run(["git", "-C", dest, "rev-parse", "HEAD"], check=True,
                              capture_output=True, text=True).stdout.strip()
        require(head == commit, "cloned commit %s does not match requested %s" % (head, commit))
    return dest


class Project:
    def __init__(self, root):
        self.root = os.path.abspath(root)
        tc_path = os.path.join(self.root, "lean-toolchain")
        require(os.path.exists(tc_path), "missing lean-toolchain in %s" % self.root)
        self.toolchain_info = parse_lean_version(open(tc_path, encoding="utf-8").read())
        self.toolchain = self.toolchain_info["full"]
        self.lean_version = self.toolchain_info["tag"]

        toml_path = os.path.join(self.root, "lakefile.toml")
        lean_path = os.path.join(self.root, "lakefile.lean")
        if os.path.exists(toml_path):
            self.lakefile_kind = "toml"
            self.cfg = tomllib.load(open(toml_path, "rb"))
        elif os.path.exists(lean_path):
            self.lakefile_kind = "lean"
            self.cfg = _parse_lakefile_lean(open(lean_path, encoding="utf-8").read(), os.path.basename(self.root))
        else:
            require(False, "neither lakefile.toml nor lakefile.lean found in %s" % self.root)

        self.name = self.cfg.get("name", os.path.basename(self.root))
        self.default_targets = list(self.cfg.get("defaultTargets", []))
        self.manifest = {}
        manifest_path = os.path.join(self.root, "lake-manifest.json")
        if os.path.exists(manifest_path):
            self.manifest = json.load(open(manifest_path, encoding="utf-8"))
        self.packages = list(self.manifest.get("packages", []))
        self.mathlib_rev = next((p.get("rev") for p in self.packages if p.get("name") == "mathlib"), None)

        self.modules, self.module_lib, self.src_dirs = self._discover_modules()
        self.commit = self._resolve_commit()
        self.comparator_configs = self._load_comparator_configs()
        self.challenge_modules = sorted({
            cfg["challenge_module"]
            for cfg in self.comparator_configs.values()
            if isinstance(cfg.get("challenge_module"), str) and cfg["challenge_module"] in self.modules
        })
        self.formalization = None
        fyaml = os.path.join(self.root, "formalization.yaml")
        if os.path.exists(fyaml):
            self.formalization = _parse_formalization_yaml(fyaml)

    def _resolve_commit(self):
        try:
            p = subprocess.run(["git", "-C", self.root, "rev-parse", "HEAD"],
                               capture_output=True, text=True, check=True)
            return p.stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            h = hashlib.sha256()
            for mod, rel in sorted(self.modules.items()):
                h.update(f"{mod}:{rel}\0".encode("utf-8"))
                h.update(open(os.path.join(self.root, rel), "rb").read())
            return "tree-" + h.hexdigest()[:35]

    def _discover_modules(self):
        pkg_src = self.cfg.get("srcDir", ".")
        libs = list(self.cfg.get("lean_lib", []))
        if not libs:
            libs = [{"name": self.name, "roots": [self.name]}]
        mods = {}
        mod_lib = {}
        src_dirs = []
        for lib in libs:
            rel_src = os.path.normpath(os.path.join(pkg_src, lib.get("srcDir", ".")))
            abs_src = os.path.normpath(os.path.join(self.root, rel_src))
            if abs_src not in src_dirs and os.path.isdir(abs_src):
                src_dirs.append(abs_src)
            if not os.path.isdir(abs_src):
                continue
            for dirpath, dirnames, filenames in os.walk(abs_src):
                dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
                for fname in sorted(filenames):
                    if not fname.endswith(".lean"):
                        continue
                    full = os.path.join(dirpath, fname)
                    rel_to_lib = os.path.relpath(full, abs_src).replace(os.sep, "/")
                    mod_name = rel_to_lib[:-len(".lean")].replace("/", ".")
                    if _lib_matches_module(lib, mod_name):
                        rel_to_root = os.path.relpath(full, self.root).replace(os.sep, "/")
                        mods[mod_name] = rel_to_root
                        mod_lib[mod_name] = lib
        return mods, mod_lib, src_dirs

    def _load_comparator_configs(self):
        configs = {}
        for fname in sorted(os.listdir(self.root)):
            if (fname == "comparator.json" or (fname.startswith("comparator-") and fname.endswith(".json"))) \
                    and os.path.isfile(os.path.join(self.root, fname)):
                try:
                    configs[fname] = json.load(open(os.path.join(self.root, fname), encoding="utf-8"))
                except ValueError:
                    pass
        return configs

    def library_of(self, module):
        if module in self.module_lib:
            return self.module_lib[module]
        found = None
        for lib in self.cfg.get("lean_lib", []):
            if _lib_matches_module(lib, module):
                found = lib
        return found

    def lean_options(self, for_module):
        flat = {}
        flatten([], self.cfg.get("leanOptions", {}), flat)
        args = list(self.cfg.get("moreLeanArgs", []))
        lib = self.library_of(for_module)
        require(lib is not None, "no lean_lib in project covers %s" % for_module)
        flatten([], lib.get("leanOptions", {}), flat)
        args += list(lib.get("moreLeanArgs", []))
        opts = ["-D%s=%s" % (k, str(v).lower() if isinstance(v, bool) else v) for k, v in sorted(flat.items())]
        return args + opts

    def olean_path(self, module):
        return os.path.join(self.root, ".lake", "build", "lib", "lean", *module.split(".")) + ".olean"

    def module_sha256(self, module):
        data = open(os.path.join(self.root, self.modules[module]), "rb").read()
        return hashlib.sha256(data).hexdigest()

    def import_graphs(self, subset=None):
        """Returns (project_graph, full_graph) over `subset` (or all project modules).
        If `subset` is given, chases reachable project imports lazily without reading all 175k files."""
        proj_graph = {}
        full_graph = {}
        if subset is None:
            for mod, rel in self.modules.items():
                text = open(os.path.join(self.root, rel), encoding="utf-8").read()
                _, names = parse_header(text)
                s = set(names)
                proj_graph[mod] = sorted(n for n in s if n in self.modules)
                full_graph[mod] = sorted(s)
            return proj_graph, full_graph

        pending = list(subset)
        seen = set()
        while pending:
            mod = pending.pop()
            if mod in seen or mod not in self.modules:
                continue
            seen.add(mod)
            text = open(os.path.join(self.root, self.modules[mod]), encoding="utf-8").read()
            _, names = parse_header(text)
            s = set(names)
            p_imps = sorted(n for n in s if n in self.modules)
            proj_graph[mod] = p_imps
            full_graph[mod] = sorted(s)
            for dep in p_imps:
                if dep not in seen:
                    pending.append(dep)
        return proj_graph, full_graph

    def resolve_focus(self, focus_specs):
        """Resolve module names or declaration names to (roots, closure_union_sorted)."""
        if not focus_specs:
            proj_graph, _ = self.import_graphs()
            return sorted(self.modules), topo_order(proj_graph, self.modules)
        roots = []
        unresolved_decls = []
        for spec in focus_specs:
            if spec in self.modules:
                roots.append(spec)
            else:
                unresolved_decls.append(spec)
        if unresolved_decls:
            for mod, rel in sorted(self.modules.items()):
                lines = open(os.path.join(self.root, rel), encoding="utf-8").read().split("\n")
                for d in list(unresolved_decls):
                    if find_declaration_lines(lines, d):
                        roots.append(mod)
                        unresolved_decls.remove(d)
                if not unresolved_decls:
                    break
            require(not unresolved_decls, "focus target(s) not found as module or declaration: %s" % unresolved_decls)
        roots = sorted(set(roots))
        proj_graph, _ = self.import_graphs(subset=roots)
        wanted = set(roots) | closure(proj_graph, roots)
        return roots, topo_order(proj_graph, wanted)

    def comparator_theorems_for_module(self, module):
        """Return (theorem_names, permitted_axioms) if `module` is a Comparator solution module."""
        for cfg in self.comparator_configs.values():
            if cfg.get("solution_module") == module and cfg.get("theorem_names"):
                axioms = cfg.get("permitted_axioms", ["propext", "Quot.sound", "Classical.choice"])
                return list(cfg["theorem_names"]), list(axioms), cfg.get("challenge_module")
        return [], ["propext", "Quot.sound", "Classical.choice"], None

    def metaprogramming_reason(self, module):
        """If `module` defines custom Lean syntax/macros/elaborators/tactics that candidates may not define,
        return the reason string; otherwise None."""
        from .grade import ALLOWED_ATTRS, FATAL, attribute_names
        from .lean_lex import scrub
        text = open(os.path.join(self.root, self.modules[module]), encoding="utf-8").read()
        body = scrub(text, blank_strings=True)
        for pat, what in FATAL:
            if pat.search(body):
                return what
        bad_attrs = sorted({a for a in attribute_names(body) if a not in ALLOWED_ATTRS})
        if bad_attrs:
            return "attributes outside the allowlist: %s" % ", ".join(bad_attrs)
        return None
