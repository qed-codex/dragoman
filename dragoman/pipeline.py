"""Pre-run token/cost estimation and round-trip execution pipeline (parallel signatures and chained accounts)."""

import concurrent.futures
import json
import os
from pathlib import Path
from decimal import Decimal

from . import metrics
from .client import Client, MILLION, money
from .grade import extract_lean, grade_candidates, grader_version, sha256_bytes
from .inputs import build_chained_accounts_context, prepare_modules, tokens
from .project import require, topo_order
from .prompts import REPO_ROOT, load_templates, prompt_version, template_hashes
from .store import (
    account_key,
    declaration_records_from_grade,
    default_grader_settings,
    judgment_key,
)

COPY_LIMIT = 12


def load_models_config(path=None):
    cfg_path = path or os.path.join(REPO_ROOT, "config", "models.json")
    return json.load(open(cfg_path, encoding="utf-8"))


def _call_usd(model_cfg, in_tokens, out_tokens):
    return (Decimal(in_tokens) * money(model_cfg["input_usd_per_million"])
            + Decimal(out_tokens) * money(model_cfg["output_usd_per_million"])) / MILLION


def estimate_run(project, prepared_map, models_cfg, *, informalizer, reformalizer,
                 reformalize_samples=1, max_module_attempts=1, prompts_dir=None):
    """Compute pre-run token and USD estimates per module and for the run (design section 6)."""
    require(informalizer in models_cfg, "unknown informalizer model: %s" % informalizer)
    require(reformalizer in models_cfg, "unknown reformalizer model: %s" % reformalizer)
    inf_cfg = models_cfg[informalizer]
    ref_cfg = models_cfg[reformalizer]
    tmpls = load_templates(prompts_dir)
    lean_ver = project.lean_version
    mathlib_rev = (project.mathlib_rev or "none")[:12]

    rows = []
    tot_expected = Decimal(0)
    tot_single_attempt = Decimal(0)
    tot_worst_case_max_out = Decimal(0)

    for iid in sorted(prepared_map):
        p = prepared_map[iid]
        if p["targets_count"] == 0:
            rows.append({
                "module": p["module"],
                "targets": 0,
                "skipped_barrel": True,
                "informalize_input_tokens": 0,
                "reformalize_input_tokens_est": 0,
                "single_attempt_expected_usd": "0.000000",
                "max_attempts_expected_usd": "0.000000",
                "worst_case_reservation_usd": "0.000000",
            })
            continue
        in_dir = p["inputs_dir"]
        src_txt = open(os.path.join(in_dir, "source.txt"), encoding="utf-8").read()
        decl_txt = open(os.path.join(in_dir, "declarations.txt"), encoding="utf-8").read()
        ctx_txt = open(os.path.join(in_dir, "context.txt"), encoding="utf-8").read()

        inf_prompt = tmpls["informalize"].format(
            LEAN_VERSION=lean_ver, MATHLIB_REV=mathlib_rev,
            DECLARATIONS=decl_txt, CONTEXT=ctx_txt, SOURCE=src_txt,
        )
        inf_in = tokens(inf_prompt)
        src_toks = max(256, p["inputs_summary"]["sizes"]["source"]["tokens_o200k_base"])
        # Empirical output estimates (including reasoning headroom where applicable)
        inf_out_est = min(int(inf_cfg["max_output_tokens"]), max(800, int(src_toks * 1.8)))
        ref_base = tmpls["reformalize"].format(
            LEAN_VERSION=lean_ver, MATHLIB_REV=mathlib_rev,
            ITEM_ID=iid, CONTEXT=ctx_txt, ACCOUNT="",
        )
        ref_in_est = tokens(ref_base) + inf_out_est
        ref_out_est = min(int(ref_cfg["max_output_tokens"]), max(800, int(src_toks * 2.2)))

        one_inf_usd = _call_usd(inf_cfg, inf_in, inf_out_est)
        one_ref_usd = _call_usd(ref_cfg, ref_in_est, ref_out_est) * Decimal(reformalize_samples)
        single_usd = one_inf_usd + one_ref_usd
        max_att_usd = single_usd * Decimal(max_module_attempts)

        worst_inf = _call_usd(inf_cfg, inf_in, int(inf_cfg["max_output_tokens"]))
        worst_ref = _call_usd(ref_cfg, ref_in_est, int(ref_cfg["max_output_tokens"])) * Decimal(reformalize_samples)
        worst_usd = worst_inf + worst_ref

        tot_single_attempt += single_usd
        tot_expected += max_att_usd
        tot_worst_case_max_out += worst_usd
        rows.append({
            "module": p["module"],
            "targets": p["targets_count"],
            "skipped_barrel": False,
            "informalize_input_tokens": inf_in,
            "informalize_output_tokens_est": inf_out_est,
            "reformalize_input_tokens_est": ref_in_est,
            "reformalize_output_tokens_est": ref_out_est,
            "single_attempt_expected_usd": f"{single_usd:.6f}",
            "max_attempts_expected_usd": f"{max_att_usd:.6f}",
            "worst_case_reservation_usd": f"{worst_usd:.6f}",
        })

    return {
        "project": project.name,
        "commit": project.commit,
        "informalizer": informalizer,
        "reformalizer": reformalizer,
        "reformalize_samples": reformalize_samples,
        "max_module_attempts": max_module_attempts,
        "modules_total": len(rows),
        "modules_with_declarations": sum(1 for r in rows if not r["skipped_barrel"]),
        "modules_barrel_zero_declarations": sum(1 for r in rows if r["skipped_barrel"]),
        "single_pass_expected_usd": f"{tot_single_attempt:.4f}",
        "up_to_max_attempts_expected_usd": f"{tot_expected:.4f}",
        "single_pass_worst_case_max_output_usd": f"{tot_worst_case_max_out:.4f}",
        "by_module": rows,
    }


def load_credentials_file(path):
    """Load KEY=VALUE credentials file without putting keys in sandbox environments."""
    creds = {}
    if not path:
        return creds
    for raw in open(path, encoding="utf-8"):
        s = raw.strip()
        if not s or s.startswith("#") or "=" not in s:
            continue
        k, v = s.split("=", 1)
        creds[k.strip()] = v.strip().strip("'\"")
    for alias, canonical in (
        ("OPENROUTER_KEY", "OPENROUTER_API_KEY"),
        ("OPENAI_KEY", "OPENAI_API_KEY"),
        ("ANTHROPIC_KEY", "ANTHROPIC_API_KEY"),
        ("GEMINI_KEY", "GEMINI_API_KEY"),
    ):
        if canonical not in creds and alias in creds:
            creds[canonical] = creds[alias]
    return creds


def run_project(project, tc_dir, tools_dir, landrun, work_dir, store, *,
                modules, models_cfg, informalizer, reformalizer, cap,
                context_mode="signatures", reformalize_samples=1, max_module_attempts=1,
                jobs=1, comparator_dir=None, credentials_path=None, provider_caps=None,
                max_http_attempts=8, base_delay=5.0, max_delay=60.0, force=False, prompts_dir=None):
    """Run Dragoman informalize -> gate -> reformalize -> sandboxed kernel grade over `modules`."""
    require(context_mode in ("signatures", "accounts"), "unsupported context_mode: %s" % context_mode)
    tmpls = load_templates(prompts_dir)
    thashes = template_hashes(prompts_dir)
    pver = prompt_version(prompts_dir)
    grev = grader_version()
    gsettings = default_grader_settings(comparator_enabled=bool(comparator_dir))

    proj_graph, _ = project.import_graphs(subset=modules)
    ordered_modules = topo_order(proj_graph, modules)

    prepared = prepare_modules(
        project, tc_dir, tools_dir, work_dir, ordered_modules,
        landrun=landrun, compile_challenge=bool(comparator_dir),
    )

    est = estimate_run(
        project, prepared, models_cfg,
        informalizer=informalizer, reformalizer=reformalizer,
        reformalize_samples=reformalize_samples, max_module_attempts=max_module_attempts,
        prompts_dir=prompts_dir,
    )
    print(json.dumps({
        "estimate": {
            "modules_total": est["modules_total"],
            "modules_with_declarations": est["modules_with_declarations"],
            "single_pass_expected_usd": est["single_pass_expected_usd"],
            "up_to_max_attempts_expected_usd": est["up_to_max_attempts_expected_usd"],
            "cap_usd": str(cap),
        }
    }, sort_keys=True), flush=True)

    ledger_dir = os.path.join(store.root, "calls")
    os.makedirs(ledger_dir, exist_ok=True)
    creds = load_credentials_file(credentials_path)
    client = Client(
        models_cfg, cap, ledger_dir, thashes,
        max_attempts=max_http_attempts, base_delay=base_delay, max_delay=max_delay,
        provider_caps=provider_caps, credentials=creds,
    )

    module_hashes = {m: prepared[m]["sha256"] for m in ordered_modules}
    existing = store.resolve_module_verifications(
        project_commit=project.commit,
        module_hashes=module_hashes,
        grader_rev=grev,
        grader_settings=gsettings,
        import_graph=proj_graph,
        context_mode=context_mode,
    )

    lean_ver = project.lean_version
    mathlib_rev = (project.mathlib_rev or "none")[:12]
    verified_account_text = {}
    for m, st in existing.items():
        if st["verified"] and st["winning_attempt"]:
            verified_account_text[m] = store.get_text(st["winning_attempt"]["account_sha256"])

    def run_one_module(mod):
        prep = prepared[mod]
        msha = prep["sha256"]
        if not force and existing.get(mod, {}).get("verified"):
            return {"module": mod, "status": "already_verified", "verified": True}

        # Zero-declaration barrel module (e.g., Zeta23.lean): verify directly with 0 LLM calls.
        if prep["targets_count"] == 0:
            code = "import RoundTrip.Context.%s\n" % mod
            rsha = store.put_blob(code)
            acc_md = "# Setting\n\nThis module re-exports imported modules and declares no new constants.\n"
            asha = store.put_blob(acc_md)
            csha = store.put_blob("")
            mod_work = os.path.join(work_dir, "workers", mod.replace(".", "_"))
            out_dir = os.path.join(mod_work, "out")
            recs, _ = grade_candidates(
                project, tc_dir, tools_dir, landrun, mod_work, prep,
                [("barrel", code.encode("utf-8"), True)], out_dir, comparator_dir=comparator_dir,
            )
            grec = recs["barrel"]
            jk = judgment_key(project.commit, msha, rsha, grev, gsettings)
            jrec = store.put_judgment(jk, {
                "project_commit": project.commit,
                "module": mod,
                "module_sha256": msha,
                "rebuild_sha256": rsha,
                "grader_revision": grev,
                "grader_settings": gsettings,
                "admitted": grec.get("admitted"),
                "failure_code": grec.get("failure_code"),
                "detail": grec.get("detail"),
                "clean_compile": grec.get("clean_compile"),
                "errors": grec.get("errors"),
                "header_mismatch": grec.get("header_mismatch"),
                "kernel_rejected": grec.get("kernel_rejected", []),
                "comparator_strict": grec.get("comparator_strict"),
                "outcomes": grec.get("outcomes", {"correct": 0, "wrong": 0, "not_decided": 0}),
                "statement_pass": grec.get("statement_pass", True),
                "kernel_pass": grec.get("kernel_pass", True),
                "full_pass": grec.get("full_pass", True),
                "declarations": [],
            })
            store.record_attempt({
                "project_commit": project.commit,
                "module": mod,
                "module_sha256": msha,
                "sample": 0,
                "reformalize_sample": 0,
                "context_mode": context_mode,
                "imported_account_hashes": {},
                "informalizer": informalizer,
                "reformalizer": reformalizer,
                "account_sha256": asha,
                "context_sha256": csha,
                "rebuild_sha256": rsha,
                "gate": {"admissible": True, "reason": None, "longest_copied_run": 0, "backtick_share": 0.0},
                "judgment_key": jk,
                "outcomes": jrec["outcomes"],
                "verified": jrec["verified"],
            })
            verified_account_text[mod] = acc_md
            return {"module": mod, "status": "verified_barrel", "verified": jrec["verified"]}

        in_dir = prep["inputs_dir"]
        src_txt = open(os.path.join(in_dir, "source.txt"), encoding="utf-8").read()
        decl_txt = open(os.path.join(in_dir, "declarations.txt"), encoding="utf-8").read()
        sig_ctx_txt = open(os.path.join(in_dir, "context.txt"), encoding="utf-8").read()
        orig_full_src = open(os.path.join(project.root, prep["path"]), encoding="utf-8").read()

        if context_mode == "accounts":
            imp_mods = proj_graph.get(mod, [])
            missing_deps = [d for d in imp_mods if d not in verified_account_text]
            if missing_deps:
                return {"module": mod, "status": "blocked_by_unverified_imports",
                        "missing_imports": missing_deps, "verified": False}
            ref_ctx_txt, imp_hashes = build_chained_accounts_context(imp_mods, verified_account_text)
        else:
            ref_ctx_txt = sig_ctx_txt
            imp_hashes = {}

        csha = store.put_blob(ref_ctx_txt)
        mod_slug = mod.replace(".", "_")
        mod_work = os.path.join(work_dir, "workers", mod_slug)

        for sample_idx in range(1, max_module_attempts + 1):
            akey = account_key(
                project.commit, msha, pver, informalizer, sample_idx,
                context_mode=context_mode, imported_account_hashes=imp_hashes,
            )
            inf_prompt = tmpls["informalize"].format(
                LEAN_VERSION=lean_ver, MATHLIB_REV=mathlib_rev,
                DECLARATIONS=decl_txt, CONTEXT=sig_ctx_txt, SOURCE=src_txt,
            )
            inf_call_id = f"{mod_slug}.s{sample_idx}.informalize.{informalizer.replace('/', '_')}.json"
            inf_res = client.call(
                informalizer,
                [{"role": "user", "content": inf_prompt}],
                Path(ledger_dir) / inf_call_id,
            )
            acc_text = inf_res["content"]
            inf_reported = inf_res.get("served_model") or inf_res.get("response_model")
            gate = metrics.account_gate(acc_text, orig_full_src, COPY_LIMIT)
            repaired = False
            repair_skipped = None

            if not gate["admissible"]:
                stop = str(inf_res.get("finish_reason") or inf_res.get("stop_reason") or "").lower()
                if not acc_text.strip() and ("max_tokens" in stop or "length" in stop):
                    repair_skipped = "max_tokens_empty"
                else:
                    rep_prompt = tmpls["account_repair"].format(REASON=gate["reason"])
                    rep_call_id = f"{mod_slug}.s{sample_idx}.repair.{informalizer.replace('/', '_')}.json"
                    rep_res = client.call(
                        informalizer,
                        [
                            {"role": "user", "content": inf_prompt},
                            {"role": "assistant", "content": acc_text},
                            {"role": "user", "content": rep_prompt},
                        ],
                        Path(ledger_dir) / rep_call_id,
                    )
                    acc_text = rep_res["content"]
                    gate = metrics.account_gate(acc_text, orig_full_src, COPY_LIMIT)
                    repaired = True

            asha = store.put_blob(acc_text)
            store.put_account(akey, {
                "account_key": akey,
                "project_commit": project.commit,
                "module": mod,
                "module_sha256": msha,
                "sample": sample_idx,
                "informalizer": informalizer,
                "informalizer_reported_id": inf_reported,
                "account_sha256": asha,
                "context_sha256": csha,
                "gate": gate,
                "repaired": repaired,
                "repair_skipped": repair_skipped,
            })

            if not gate["admissible"]:
                store.record_attempt({
                    "project_commit": project.commit,
                    "module": mod,
                    "module_sha256": msha,
                    "sample": sample_idx,
                    "reformalize_sample": 0,
                    "context_mode": context_mode,
                    "imported_account_hashes": imp_hashes,
                    "informalizer": informalizer,
                    "informalizer_reported_id": inf_reported,
                    "reformalizer": reformalizer,
                    "account_sha256": asha,
                    "context_sha256": csha,
                    "rebuild_sha256": None,
                    "gate": gate,
                    "judgment_key": None,
                    "outcomes": {"correct": 0, "wrong": 0, "not_decided": 0},
                    "verified": False,
                })
                continue

            for k_idx in range(1, reformalize_samples + 1):
                ref_prompt = tmpls["reformalize"].format(
                    LEAN_VERSION=lean_ver, MATHLIB_REV=mathlib_rev,
                    ITEM_ID=mod, CONTEXT=ref_ctx_txt, ACCOUNT=acc_text,
                )
                ref_call_id = f"{mod_slug}.s{sample_idx}.r{k_idx}.reformalize.{reformalizer.replace('/', '_')}.json"
                ref_res = client.call(
                    reformalizer,
                    [{"role": "user", "content": ref_prompt}],
                    Path(ledger_dir) / ref_call_id,
                )
                raw_resp = ref_res["content"].encode("utf-8")
                code_str, _ = extract_lean(ref_res["content"], False)
                rsha = store.put_blob((code_str or "").encode("utf-8"))
                raw_sha = store.put_blob(raw_resp)

                jk = judgment_key(project.commit, msha, rsha, grev, gsettings)
                jrec = store.get_judgment(jk)
                if jrec is None or code_str is None:
                    cname = f"s{sample_idx}_r{k_idx}"
                    out_dir = os.path.join(mod_work, "grade", cname)
                    recs, _ = grade_candidates(
                        project, tc_dir, tools_dir, landrun, mod_work, prep,
                        [(cname, raw_resp, False)], out_dir, comparator_dir=comparator_dir,
                    )
                    grec = recs[cname]
                    decls = declaration_records_from_grade(grec, rsha)
                    jrec = store.put_judgment(jk, {
                        "project_commit": project.commit,
                        "module": mod,
                        "module_sha256": msha,
                        "rebuild_sha256": rsha,
                        "raw_response_sha256": raw_sha,
                        "grader_revision": grev,
                        "grader_settings": gsettings,
                        "admitted": grec.get("admitted"),
                        "failure_code": grec.get("failure_code"),
                        "detail": grec.get("detail"),
                        "clean_compile": grec.get("clean_compile"),
                        "errors": grec.get("errors"),
                        "header_mismatch": grec.get("header_mismatch"),
                        "kernel_rejected": grec.get("kernel_rejected", []),
                        "comparator_strict": grec.get("comparator_strict"),
                        "outcomes": grec.get("outcomes", {"correct": 0, "wrong": 0, "not_decided": 0}),
                        "statement_pass": grec.get("statement_pass", False),
                        "kernel_pass": grec.get("kernel_pass", False),
                        "full_pass": grec.get("full_pass", False),
                        "declarations": decls,
                        "linked_accounts": [{"account_sha256": asha, "sample": sample_idx}],
                    })

                store.record_attempt({
                    "project_commit": project.commit,
                    "module": mod,
                    "module_sha256": msha,
                    "sample": sample_idx,
                    "reformalize_sample": k_idx,
                    "context_mode": context_mode,
                    "imported_account_hashes": imp_hashes,
                    "informalizer": informalizer,
                    "informalizer_reported_id": inf_reported,
                    "reformalizer": reformalizer,
                    "reformalizer_reported_id": ref_res.get("served_model") or ref_res.get("response_model"),
                    "account_sha256": asha,
                    "context_sha256": csha,
                    "rebuild_sha256": rsha,
                    "gate": gate,
                    "judgment_key": jk,
                    "outcomes": jrec["outcomes"],
                    "verified": jrec["verified"],
                })
                if jrec["verified"]:
                    verified_account_text[mod] = acc_text
                    return {"module": mod, "status": "verified", "verified": True, "outcomes": jrec["outcomes"]}

        return {"module": mod, "status": "unverified", "verified": False}

    results = []
    if context_mode == "accounts" or jobs <= 1:
        for mod in ordered_modules:
            results.append(run_one_module(mod))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(run_one_module, ordered_modules))

    spent, reserved = client.totals()
    return {
        "project": project.name,
        "commit": project.commit,
        "grader_revision": grev,
        "context_mode": context_mode,
        "spent_usd": str(spent),
        "reserved_usd": str(reserved),
        "modules_verified": sum(1 for r in results if r.get("verified")),
        "modules_total": len(results),
        "results": results,
    }
