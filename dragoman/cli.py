"""Command-line interface for Dragoman."""

import argparse
import json
import os
import sys

from .grade import grade_candidates, grader_version, make_identity_candidate_code
from .inputs import prepare_modules
from .pipeline import estimate_run, load_models_config, run_project
from .project import Project, clone_project, require
from .store import Store, default_grader_settings
from .toolchain import build_project, ensure_toolchain, ensure_tools


def _load_project_from_args(args):
    if getattr(args, "url", None):
        require(getattr(args, "clone_dir", None), "--clone-dir is required with --url")
        root = clone_project(args.url, getattr(args, "commit", None), args.clone_dir)
    else:
        root = args.project
    proj = Project(root)
    if getattr(args, "commit", None):
        require(proj.commit == args.commit,
                "project HEAD %s does not match --commit %s" % (proj.commit, args.commit))
    return proj


def cmd_inspect(args):
    proj = _load_project_from_args(args)
    roots, closure_mods = proj.resolve_focus(args.focus) if args.focus else (None, sorted(proj.modules))
    out = {
        "name": proj.name,
        "commit": proj.commit,
        "toolchain": proj.toolchain,
        "lean_version": proj.lean_version,
        "lakefile": proj.lakefile_kind,
        "mathlib_rev": proj.mathlib_rev,
        "total_modules": len(proj.modules),
        "selected_modules": len(closure_mods),
        "focus_roots": roots,
        "comparator_configs": sorted(proj.comparator_configs.keys()),
        "has_formalization_yaml": proj.formalization is not None,
    }
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2, sort_keys=True)
            f.write("\n")
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


def cmd_build_tools(args):
    tc_dir, bin_dir = ensure_tools(args.toolchain, args.work, elan_home=args.elan_home,
                                   export_seed_repo=args.export_seed_repo)
    print(json.dumps({"toolchain_dir": tc_dir, "tools_dir": bin_dir}, sort_keys=True))
    return 0


def cmd_selftest(args):
    from . import selftest
    tc_dir, bin_dir = ensure_tools(args.toolchain, args.work, elan_home=args.elan_home,
                                   export_seed_repo=args.export_seed_repo)
    return selftest.run_selftest(
        toolchain_dir=tc_dir,
        tools_dir=bin_dir,
        landrun=args.landrun,
        work_dir=args.work,
        out_path=args.out,
        memory_mib=args.memory_mib,
    )


def cmd_build(args):
    proj = _load_project_from_args(args)
    tc_dir = ensure_toolchain(proj.toolchain, elan_home=args.elan_home)
    targets = args.targets
    if not targets and args.focus:
        roots, _ = proj.resolve_focus(args.focus)
        targets = roots
    rec = build_project(
        proj, tc_dir, args.work,
        landrun=args.landrun,
        targets=targets,
        mathlib_cache=args.mathlib_cache,
        out_record_path=args.out,
        events_path=args.events,
        log_path=args.log,
        timeout=args.timeout,
        memory_mib=args.memory_mib,
    )
    print(json.dumps({
        "project": rec["project"],
        "status": rec["status"],
        "wall_seconds": rec["wall_seconds"],
        "cpu_seconds": rec["cpu_seconds"],
        "modules_built": rec["modules_built"],
    }, sort_keys=True))
    return 0


def cmd_prepare(args):
    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    if args.modules:
        mods = args.modules
    elif args.focus:
        _, mods = proj.resolve_focus(args.focus)
    else:
        mods = [m for m in sorted(proj.modules) if os.path.exists(proj.olean_path(m))]
    prepared = prepare_modules(
        proj, tc_dir, bin_dir, args.work, mods,
        landrun=args.landrun, out_dir=args.out_dir,
        compile_challenge=not args.no_challenge,
    )
    print(json.dumps({"prepared_modules": len(prepared)}, sort_keys=True))
    return 0


def cmd_grade_identity(args):
    import concurrent.futures
    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    if args.modules:
        raw_mods = args.modules
    elif args.focus:
        _, raw_mods = proj.resolve_focus(args.focus)
    else:
        raw_mods = [m for m in sorted(proj.modules) if os.path.exists(proj.olean_path(m))]

    chal_set = set(proj.challenge_modules) if not args.modules else set()
    mods = []
    skipped_meta = []
    skipped_challenge = []
    for m in raw_mods:
        if m in chal_set:
            skipped_challenge.append(m)
            continue
        reason = proj.metaprogramming_reason(m)
        if reason:
            skipped_meta.append({"module": m, "reason": reason})
        else:
            mods.append(m)

    prepared = prepare_modules(
        proj, tc_dir, bin_dir, args.work, mods,
        landrun=args.landrun, compile_context=True, compile_challenge=False,
    )
    proj_mods_set = set(proj.modules)
    out_base = os.path.abspath(args.out)
    os.makedirs(out_base, exist_ok=True)

    def grade_mod(m):
        prep = prepared[m]
        mod_out = os.path.join(out_base, "modules", m.replace(".", os.sep))
        rec_file = os.path.join(mod_out, "records.jsonl")
        if os.path.exists(rec_file) and not args.force:
            lines = [json.loads(ln) for ln in open(rec_file, encoding="utf-8") if ln.strip()]
            if lines and lines[0].get("module_sha256") == prep["sha256"]:
                r = lines[0]
            else:
                r = None
        else:
            r = None
        if r is None:
            orig_src = open(os.path.join(proj.root, prep["path"]), encoding="utf-8").read()
            cand_code = make_identity_candidate_code(orig_src, prep["item"], proj_mods_set)
            mod_work = os.path.join(os.path.abspath(args.work), "id-workers", m.replace(".", "_"))
            recs, _ = grade_candidates(
                proj, tc_dir, bin_dir, args.landrun, mod_work, prep,
                [("identity", cand_code.encode("utf-8"), True)],
                mod_out,
                comparator_dir=args.comparator,
                memory_mib=args.memory_mib,
            )
            r = recs["identity"]
        comp_ok = (r.get("comparator_strict") is None or r["comparator_strict"].get("result") == "pass")
        ok = (
            r.get("admitted") is True
            and r.get("failure_code") is None
            and r.get("statement_pass") is True
            and r.get("kernel_pass") is True
            and r.get("full_pass") is True
            and (r.get("outcomes") or {}).get("wrong", 0) == 0
            and (r.get("outcomes") or {}).get("not_decided", 0) == 0
            and comp_ok
        )
        row = {
            "module": m,
            "targets": prep["targets_count"],
            "pass": ok,
            "clean_compile": r.get("clean_compile"),
            "statement_pass": r.get("statement_pass"),
            "kernel_pass": r.get("kernel_pass"),
            "full_pass": r.get("full_pass"),
            "outcomes": r.get("outcomes"),
            "comparator_strict": r.get("comparator_strict"),
            "failure_code": r.get("failure_code"),
            "detail": r.get("detail"),
        }
        print(json.dumps(row, sort_keys=True), flush=True)
        return row

    if args.jobs <= 1:
        summary = [grade_mod(m) for m in mods]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            summary = list(ex.map(grade_mod, mods))

    all_pass = all(s["pass"] for s in summary)
    report = {
        "project": proj.name,
        "commit": proj.commit,
        "toolchain": proj.toolchain,
        "grader_revision": grader_version(),
        "modules_tested": len(summary),
        "modules_passed": sum(1 for s in summary if s["pass"]),
        "skipped_challenge_modules": skipped_challenge,
        "skipped_metaprogramming_modules": skipped_meta,
        "declarations_total": sum(s["targets"] for s in summary),
        "declarations_correct": sum((s["outcomes"] or {}).get("correct", 0) for s in summary),
        "all_pass": all_pass,
        "modules": summary,
    }
    with open(os.path.join(out_base, "identity-summary.json"), "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, sort_keys=True)
        f.write("\n")
    return 0 if all_pass else 1


def cmd_estimate(args):
    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    if args.modules:
        mods = [m for m in args.modules if not proj.metaprogramming_reason(m)]
    elif args.focus:
        _, raw_mods = proj.resolve_focus(args.focus)
        mods = [m for m in raw_mods if m not in set(proj.challenge_modules) and not proj.metaprogramming_reason(m)]
    else:
        mods = [m for m in sorted(proj.modules)
                if os.path.exists(proj.olean_path(m)) and m not in set(proj.challenge_modules)
                and not proj.metaprogramming_reason(m)]
    prepared = prepare_modules(
        proj, tc_dir, bin_dir, args.work, mods,
        landrun=args.landrun, compile_context=False, compile_challenge=False,
    )
    models_cfg = load_models_config(args.models_config)
    est = estimate_run(
        proj, prepared, models_cfg,
        informalizer=args.informalizer,
        reformalizer=args.reformalizer,
        reformalize_samples=args.reformalize_samples,
        max_module_attempts=args.max_attempts,
    )
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(est, f, indent=2, sort_keys=True)
            f.write("\n")
    summary = dict(est)
    summary.pop("by_module", None)
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


def cmd_run(args):
    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    if args.modules:
        mods = [m for m in args.modules if not proj.metaprogramming_reason(m)]
    elif args.focus:
        _, raw_mods = proj.resolve_focus(args.focus)
        mods = [m for m in raw_mods if m not in set(proj.challenge_modules) and not proj.metaprogramming_reason(m)]
    else:
        mods = [m for m in sorted(proj.modules)
                if os.path.exists(proj.olean_path(m)) and m not in set(proj.challenge_modules)
                and not proj.metaprogramming_reason(m)]
    models_cfg = load_models_config(args.models_config)
    store = Store(args.store)
    res = run_project(
        proj, tc_dir, bin_dir, args.landrun, args.work, store,
        modules=mods,
        models_cfg=models_cfg,
        informalizer=args.informalizer,
        reformalizer=args.reformalizer,
        cap=args.cap,
        context_mode=args.context,
        reformalize_samples=args.reformalize_samples,
        max_module_attempts=args.max_attempts,
        jobs=args.jobs,
        comparator_dir=args.comparator,
        credentials_path=args.credentials,
        force=args.force,
    )
    print(json.dumps({k: v for k, v in res.items() if k != "results"}, indent=2, sort_keys=True))
    return 0


def cmd_regrade(args):
    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    store = Store(args.store)
    res = store.regrade_offline(proj, tc_dir, bin_dir, args.landrun, args.work,
                                comparator_dir=args.comparator)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


def cmd_export(args):
    proj = _load_project_from_args(args)
    store = Store(args.store)
    proj_graph, _ = proj.import_graphs()
    mod_hashes = {m: proj.module_sha256(m) for m in proj.modules}
    gsettings = default_grader_settings(comparator_enabled=args.comparator_enabled)
    batch = store.export_qed_codex(
        args.out,
        project_commit=proj.commit,
        grader_rev=grader_version(),
        grader_settings=gsettings,
        module_hashes=mod_hashes,
        import_graph=proj_graph,
        context_mode=args.context,
        only_fully_verified=not args.allow_partial,
    )
    print(json.dumps(batch["headline"], indent=2, sort_keys=True))
    return 0




def _read_modules_file(path):
    with open(path, encoding="utf-8") as f:
        raw = f.read().strip()
    if raw.startswith("["):
        return list(json.loads(raw))
    return [ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")]


def _load_extra_packages_config(config_path, *, elan_home=None, landrun=None, default_comparator=None):
    from . import desk

    with open(config_path, encoding="utf-8") as f:
        raw = json.load(f)
    if isinstance(raw, dict) and "packages" in raw and isinstance(raw["packages"], (dict, list)):
        raw = raw["packages"]
    if isinstance(raw, list):
        entries = [(item.get("package") or item.get("slug") if isinstance(item, dict) else None, item) for item in raw]
    elif isinstance(raw, dict):
        entries = list(raw.items())
    else:
        require(False, "--packages-config must contain a JSON object or list")

    extra = {}
    seen_works = set()
    seen_stores = set()
    for slug, cfg in entries:
        require(isinstance(slug, str) and slug, "invalid package slug in --packages-config")
        require(slug not in extra, f"duplicate package slug {slug!r} in --packages-config")
        require(isinstance(cfg, dict), f"expected JSON object for package {slug}")
        pkg_work = cfg.get("work") or cfg.get("work_dir")
        require(bool(pkg_work), f"missing 'work' directory for package {slug}")
        pkg_store_path = cfg.get("store")
        require(bool(pkg_store_path), f"missing 'store' directory for package {slug}")
        work_real = os.path.realpath(pkg_work)
        store_real = os.path.realpath(pkg_store_path)
        require(work_real not in seen_works, f"duplicate work directory {work_real!r} for package {slug}")
        require(store_real not in seen_stores, f"duplicate store directory {store_real!r} for package {slug}")
        seen_works.add(work_real)
        seen_stores.add(store_real)
        pkg_proj = Project(cfg["project"])
        if cfg.get("commit"):
            require(pkg_proj.commit == cfg["commit"],
                    "package %s HEAD %s does not match commit %s" % (slug, pkg_proj.commit, cfg["commit"]))
        pkg_tc_dir, pkg_bin_dir = ensure_tools(pkg_proj.toolchain, pkg_work, elan_home=elan_home)
        if cfg.get("modules"):
            raw_mods = list(cfg["modules"])
        elif cfg.get("modules_file"):
            raw_mods = _read_modules_file(cfg["modules_file"])
        elif cfg.get("focus"):
            _, raw_mods = pkg_proj.resolve_focus(cfg["focus"])
        else:
            raw_mods = sorted(pkg_proj.modules)
        eval_mods = [
            m for m in raw_mods
            if m not in set(pkg_proj.challenge_modules) and not pkg_proj.metaprogramming_reason(m)
        ]
        if cfg.get("prepared_dir"):
            prepared = desk.load_prepared_dir(pkg_proj, cfg["prepared_dir"], pkg_work, eval_mods)
            eval_mods = [m for m in eval_mods if m in prepared]
        else:
            prepared = prepare_modules(
                pkg_proj, pkg_tc_dir, pkg_bin_dir, pkg_work, eval_mods,
                landrun=landrun, compile_context=False, compile_challenge=False,
            )
        pkg_store = Store(cfg["store"])
        pkg_comp = cfg["comparator"] if "comparator" in cfg else default_comparator
        extra[slug] = {
            "project": pkg_proj,
            "tc_dir": pkg_tc_dir,
            "tools_dir": pkg_bin_dir,
            "work_dir": pkg_work,
            "prepared_map": prepared,
            "ordered_modules": eval_mods,
            "store": pkg_store,
            "comparator_dir": pkg_comp,
        }
    return extra


def cmd_desk(args):
    from decimal import Decimal
    from pathlib import Path as _Path
    from .client import Client
    from . import desk
    from .prompts import template_hashes
    from .pipeline import load_credentials_file

    proj = _load_project_from_args(args)
    tc_dir, bin_dir = ensure_tools(proj.toolchain, args.work, elan_home=args.elan_home)
    if args.modules:
        raw_mods = list(args.modules)
    elif getattr(args, "modules_file", None):
        raw_mods = _read_modules_file(args.modules_file)
    elif args.focus:
        _, raw_mods = proj.resolve_focus(args.focus)
    else:
        raw_mods = sorted(proj.modules)
    eval_mods = [m for m in raw_mods if m not in set(proj.challenge_modules) and not proj.metaprogramming_reason(m)]
    if args.prepared_dir:
        prepared = desk.load_prepared_dir(proj, args.prepared_dir, args.work, eval_mods)
        eval_mods = [m for m in eval_mods if m in prepared]
    else:
        prepared = prepare_modules(
            proj, tc_dir, bin_dir, args.work, eval_mods,
            landrun=args.landrun, compile_context=False, compile_challenge=False,
        )
    st = Store(args.store)
    extra_pkgs = {}
    if getattr(args, "packages_config", None):
        extra_pkgs = _load_extra_packages_config(
            args.packages_config, elan_home=args.elan_home,
            landrun=args.landrun, default_comparator=args.comparator,
        )
        primary_work = os.path.realpath(args.work)
        primary_store = os.path.realpath(st.root)
        for slug, b in extra_pkgs.items():
            require(slug != args.package_slug, f"duplicate package slug {slug!r} matches --package-slug")
            require(os.path.realpath(b["work_dir"]) != primary_work,
                    f"package {slug!r} shares work directory with primary package")
            require(os.path.realpath(b["store"].root) != primary_store,
                    f"package {slug!r} shares store directory with primary package")
    models_cfg = load_models_config(args.models_config)
    creds = load_credentials_file(args.credentials)
    ledger_dir = os.path.join(st.root, "calls")
    os.makedirs(ledger_dir, exist_ok=True)
    client_obj = Client(models_cfg, Decimal(str(args.cap)), _Path(ledger_dir), template_hashes(), credentials=creds)
    if getattr(args, "secret_file", None):
        secret = _Path(args.secret_file).read_text(encoding="utf-8").strip()
        require(bool(secret), f"secret file {args.secret_file} must hold the desk origin secret")
    else:
        secret = os.environ.get(args.secret_env, "").strip()
        require(bool(secret), f"environment variable {args.secret_env} must hold the desk origin secret")
    dstate = desk.DeskState(
        project=proj, tc_dir=tc_dir, tools_dir=bin_dir, landrun=args.landrun, work_dir=args.work,
        prepared_map=prepared, ordered_modules=eval_mods, st=st, client_obj=client_obj,
        reformalizer=args.reformalizer, origin_secret=secret, comparator_dir=args.comparator,
        expected_package=args.package_slug, extra_packages=extra_pkgs,
    )
    srv = desk.serve_desk(dstate, host=args.host, port=args.port)
    pkg_counts = {args.package_slug: len(eval_mods)}
    for slug, b in extra_pkgs.items():
        pkg_counts[slug] = len(b["ordered_modules"])
    print(json.dumps({
        "listening": f"http://{args.host}:{args.port}",
        "modules": sum(pkg_counts.values()),
        "packages": pkg_counts,
    }), flush=True)
    srv.serve_forever()
    return 0


def build_parser():
    ap = argparse.ArgumentParser(prog="dragoman", description="Verified English accounts of Lean 4 projects.")
    sub = ap.add_subparsers(dest="command", required=True)

    def add_proj_args(p):
        g = p.add_mutually_exclusive_group(required=True)
        g.add_argument("--project", help="Path to local Lake project")
        g.add_argument("--url", help="Git URL of Lake project")
        p.add_argument("--commit", help="Pinned git commit SHA")
        p.add_argument("--clone-dir", help="Destination folder when cloning --url")

    p_ins = sub.add_parser("inspect", help="Inspect a Lake project, its modules, Palomar metadata, and focus closure")
    add_proj_args(p_ins)
    p_ins.add_argument("--focus", nargs="*", help="Focus modules or declarations")
    p_ins.add_argument("--out", help="Write JSON output to file")
    p_ins.set_defaults(func=cmd_inspect)

    p_bt = sub.add_parser("build-tools", help="Build Dragoman's Lean tools and lean4export for a toolchain")
    p_bt.add_argument("--toolchain", required=True)
    p_bt.add_argument("--work", required=True)
    p_bt.add_argument("--elan-home")
    p_bt.add_argument("--export-seed-repo")
    p_bt.set_defaults(func=cmd_build_tools)

    p_st = sub.add_parser("selftest", help="Run admission tests and the checker self-test on a toolchain")
    p_st.add_argument("--toolchain", required=True)
    p_st.add_argument("--work", required=True)
    p_st.add_argument("--landrun", required=True)
    p_st.add_argument("--elan-home")
    p_st.add_argument("--export-seed-repo")
    p_st.add_argument("--memory-mib", type=int, default=6144)
    p_st.add_argument("--out", help="Output JSON path")
    p_st.set_defaults(func=cmd_selftest)

    p_bld = sub.add_parser("build", help="Build a Lake project inside the sandbox")
    add_proj_args(p_bld)
    p_bld.add_argument("--work", required=True)
    p_bld.add_argument("--landrun", required=True)
    p_bld.add_argument("--elan-home")
    p_bld.add_argument("--targets", nargs="*")
    p_bld.add_argument("--focus", nargs="*")
    p_bld.add_argument("--mathlib-cache", action="store_true")
    p_bld.add_argument("--timeout", type=int, default=7200)
    p_bld.add_argument("--memory-mib", type=int, default=16384)
    p_bld.add_argument("--out")
    p_bld.add_argument("--events")
    p_bld.add_argument("--log")
    p_bld.set_defaults(func=cmd_build)

    p_prep = sub.add_parser("prepare", help="Extract targets, context packs, and compile harness files")
    add_proj_args(p_prep)
    p_prep.add_argument("--work", required=True)
    p_prep.add_argument("--landrun")
    p_prep.add_argument("--elan-home")
    p_prep.add_argument("--modules", nargs="*")
    p_prep.add_argument("--focus", nargs="*")
    p_prep.add_argument("--out-dir")
    p_prep.add_argument("--no-challenge", action="store_true")
    p_prep.set_defaults(func=cmd_prepare)

    p_gi = sub.add_parser("grade-identity", help="Grade a built project's own modules as identity candidates")
    add_proj_args(p_gi)
    p_gi.add_argument("--work", required=True)
    p_gi.add_argument("--landrun", required=True)
    p_gi.add_argument("--out", required=True)
    p_gi.add_argument("--elan-home")
    p_gi.add_argument("--modules", nargs="*")
    p_gi.add_argument("--focus", nargs="*")
    p_gi.add_argument("--comparator")
    p_gi.add_argument("--jobs", type=int, default=1)
    p_gi.add_argument("--force", action="store_true")
    p_gi.add_argument("--memory-mib", type=int, default=6144)
    p_gi.set_defaults(func=cmd_grade_identity)

    p_est = sub.add_parser("estimate", help="Print pre-run token and USD estimates with zero model calls")
    add_proj_args(p_est)
    p_est.add_argument("--work", required=True)
    p_est.add_argument("--informalizer", required=True)
    p_est.add_argument("--reformalizer", required=True)
    p_est.add_argument("--reformalize-samples", type=int, default=1)
    p_est.add_argument("--max-attempts", type=int, default=1)
    p_est.add_argument("--modules", nargs="*")
    p_est.add_argument("--focus", nargs="*")
    p_est.add_argument("--models-config")
    p_est.add_argument("--elan-home")
    p_est.add_argument("--landrun")
    p_est.add_argument("--out")
    p_est.set_defaults(func=cmd_estimate)

    p_run = sub.add_parser("run", help="Run round-trip informalization and kernel verification under --cap")
    add_proj_args(p_run)
    p_run.add_argument("--work", required=True)
    p_run.add_argument("--store", required=True)
    p_run.add_argument("--landrun", required=True)
    p_run.add_argument("--informalizer", required=True)
    p_run.add_argument("--reformalizer", required=True)
    p_run.add_argument("--cap", required=True, help="Hard USD spend cap")
    p_run.add_argument("--context", choices=("signatures", "accounts"), default="signatures")
    p_run.add_argument("--reformalize-samples", type=int, default=1)
    p_run.add_argument("--max-attempts", type=int, default=1)
    p_run.add_argument("--jobs", type=int, default=1)
    p_run.add_argument("--modules", nargs="*")
    p_run.add_argument("--focus", nargs="*")
    p_run.add_argument("--comparator")
    p_run.add_argument("--models-config")
    p_run.add_argument("--credentials")
    p_run.add_argument("--elan-home")
    p_run.add_argument("--force", action="store_true")
    p_run.set_defaults(func=cmd_run)

    p_reg = sub.add_parser("regrade", help="Offline regrade all saved rebuilds with zero LLM calls")
    add_proj_args(p_reg)
    p_reg.add_argument("--work", required=True)
    p_reg.add_argument("--store", required=True)
    p_reg.add_argument("--landrun", required=True)
    p_reg.add_argument("--comparator")
    p_reg.add_argument("--elan-home")
    p_reg.set_defaults(func=cmd_regrade)

    p_exp = sub.add_parser("export", help="Batch-export verified accounts and records for QED Codex")
    add_proj_args(p_exp)
    p_exp.add_argument("--store", required=True)
    p_exp.add_argument("--out", required=True)
    p_exp.add_argument("--context", choices=("signatures", "accounts"), default="signatures")
    p_exp.add_argument("--comparator-enabled", action="store_true")
    p_exp.add_argument("--allow-partial", action="store_true")
    p_exp.set_defaults(func=cmd_export)

    p_desk = sub.add_parser("desk", help="Run loopback verification worker for /desk/next and /desk/submit")
    add_proj_args(p_desk)
    p_desk.add_argument("--work", required=True)
    p_desk.add_argument("--store", required=True)
    p_desk.add_argument("--landrun", required=True)
    p_desk.add_argument("--reformalizer", default="deepseek/deepseek-v4.1-flash-1017")
    p_desk.add_argument("--cap", required=True, help="Hard cumulative USD spend cap")
    p_desk.add_argument("--host", default="127.0.0.1")
    p_desk.add_argument("--port", type=int, default=8815)
    p_desk.add_argument("--secret-env", default="DESK_ORIGIN_SECRET")
    p_desk.add_argument("--secret-file", help="Path to file containing the desk origin bearer secret")
    p_desk.add_argument("--package-slug", default="riemann-hypothesis")
    p_desk.add_argument("--packages-config", help="JSON file mapping extra package slugs to project/prepared/store/work paths")
    p_desk.add_argument("--prepared-dir", help="Pre-extracted inputs directory from 'dragoman prepare'")
    p_desk.add_argument("--modules", nargs="*")
    p_desk.add_argument("--modules-file", help="Newline- or JSON-formatted module list file")
    p_desk.add_argument("--focus", nargs="*")
    p_desk.add_argument("--comparator")
    p_desk.add_argument("--models-config")
    p_desk.add_argument("--credentials")
    p_desk.add_argument("--elan-home")
    p_desk.set_defaults(func=cmd_desk)

    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
