"""Offline unit, store, client, admission, and privacy tests for Dragoman."""

import json
import os
import re
import subprocess
import tempfile
import unittest
from decimal import Decimal
from pathlib import Path

from dragoman import client, grade, inputs, lean_lex, metrics, pipeline, project, prompts, store, toolchain


class ProjectDiscoveryTests(unittest.TestCase):
    def test_lean_version_validation(self):
        v1 = project.parse_lean_version("leanprover/lean4:v4.32.0")
        self.assertEqual(v1["tag"], "v4.32.0")
        self.assertEqual(v1["tuple"][:3], (4, 32, 0))
        v2 = project.parse_lean_version("leanprover/lean4:v4.33.0-rc2\n")
        self.assertEqual(v2["tag"], "v4.33.0-rc2")
        with self.assertRaises(project.ProjectError):
            project.parse_lean_version("leanprover/lean4:v4.31.0")

    def test_export_pins_per_version(self):
        self.assertEqual(toolchain.lean4export_rev_for("v4.32.0"), "4e7915201d3f9f04470d9eae002fa695f7cdc589")
        self.assertEqual(toolchain.lean4export_rev_for("leanprover/lean4:v4.33.0-rc2"),
                         "9fb131bb100eb32ccf6836f14e4f8328d13b6792")
        self.assertEqual(toolchain.lean4export_rev_for("v4.33.1"), "15f6055e299ad5b89345e533cc2192f4cc00f659")

    def test_root_layout_and_src_layout_discovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            # Root layout (like zeta23) with non-library folders test/ and docbuild/
            p1 = Path(tmp) / "proj_root"
            (p1 / "Zeta" / "Sub").mkdir(parents=True)
            (p1 / "test").mkdir()
            (p1 / "docbuild").mkdir()
            (p1 / "lean-toolchain").write_text("leanprover/lean4:v4.33.0-rc2\n")
            (p1 / "lakefile.toml").write_text(
                'name = "Zeta"\n[leanOptions]\npp.unicode.fun = true\n'
                '[[lean_lib]]\nname = "Zeta"\n[[lean_lib]]\nname = "Challenge"\nroots = ["Challenge"]\n'
            )
            (p1 / "Zeta.lean").write_text("import Zeta.Sub.Leaf\n")
            (p1 / "Zeta" / "Sub" / "Leaf.lean").write_text("def zetaLeaf : Nat := 1\n")
            (p1 / "Challenge.lean").write_text("import Zeta\ntheorem mainGoal : zetaLeaf = 1 := rfl\n")
            (p1 / "test" / "Scratch.lean").write_text("def ignoredTest : Nat := 0\n")
            (p1 / "docbuild" / "BuildDocs.lean").write_text("def ignoredDoc : Nat := 0\n")

            pr = project.Project(str(p1))
            self.assertEqual(sorted(pr.modules.keys()), ["Challenge", "Zeta", "Zeta.Sub.Leaf"])
            self.assertIn("-Dpp.unicode.fun=true", pr.lean_options("Zeta.Sub.Leaf"))

            # Focus by declaration name resolves to Challenge and its transitive closure
            roots, closure_mods = pr.resolve_focus(["mainGoal"])
            self.assertEqual(roots, ["Challenge"])
            self.assertEqual(closure_mods, ["Zeta.Sub.Leaf", "Zeta", "Challenge"])

            # src/ layout (like riemann-hypothesis)
            p2 = Path(tmp) / "proj_src"
            (p2 / "src" / "Foo").mkdir(parents=True)
            (p2 / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
            (p2 / "lakefile.toml").write_text(
                'name = "rh"\nsrcDir = "src"\n[[lean_lib]]\nname = "Foo"\nroots = ["Foo"]\n'
            )
            (p2 / "src" / "Foo" / "Bar.lean").write_text("theorem bar : True := trivial\n")
            pr2 = project.Project(str(p2))
            self.assertEqual(pr2.modules, {"Foo.Bar": "src/Foo/Bar.lean"})

    def test_lakefile_lean_fallback_and_cycle_detection(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "lean_cfg"
            (p / "Pkg").mkdir(parents=True)
            (p / "lean-toolchain").write_text("leanprover/lean4:v4.32.0\n")
            (p / "lakefile.lean").write_text(
                'import Lake\nopen Lake DSL\npackage «Pkg» where\nlean_lib «Pkg» where\n'
            )
            (p / "Pkg" / "A.lean").write_text("import Pkg.B\n")
            (p / "Pkg" / "B.lean").write_text("import Pkg.A\n")
            pr = project.Project(str(p))
            self.assertIn("Pkg.A", pr.modules)
            g, _ = pr.import_graphs()
            with self.assertRaises(project.ProjectError):
                project.topo_order(g)


class MetricsAndAdmissionTests(unittest.TestCase):
    def test_account_gate_rejects_empty_fences_and_copied_runs(self):
        src = "theorem foo (a b c d e f g h : Nat) : a + b + c + d = d + c + b + a := by omega\n"
        self.assertEqual(metrics.account_gate("", src, 12)["admissible"], False)
        self.assertEqual(metrics.account_gate("   \n\u200b  ", src, 12)["admissible"], False)
        self.assertEqual(metrics.account_gate("`` ``", src, 12)["admissible"], False)
        self.assertEqual(metrics.account_gate("Prose\n```lean\ndef x := 1\n```\n", src, 12)["admissible"], False)
        copied = "We prove theorem foo (a b c d e f g h : Nat) : a + b + c + d = d + c + b + a in detail."
        self.assertEqual(metrics.account_gate(copied, src, 12)["admissible"], False)
        valid = "Section D1 covers `foo`, showing commutativity of four natural-number summands."
        res = metrics.account_gate(valid, src, 12)
        self.assertTrue(res["admissible"])

    def test_all_admission_cases(self):
        from dragoman.selftest import run_admission_checks
        res = run_admission_checks()
        self.assertTrue(res["all_pass"], msg=json.dumps(res["failures"], indent=2))
        self.assertGreaterEqual(res["count"], 50)

    def test_proof_start_ignores_comments_and_strings(self):
        decl = 'theorem tricky (s : String := ":= where") /- := -/ : True :=\n  trivial'
        idx = inputs.proof_start(decl)
        self.assertIsNotNone(idx)
        self.assertEqual(decl[idx:idx + 2], ":=")
        self.assertTrue(decl[:idx].endswith(": True "))


class StoreInvalidationAndExportTests(unittest.TestCase):
    def test_no_union_across_attempts_and_3a_export_rules(self):
        with tempfile.TemporaryDirectory() as tmp:
            st = store.Store(os.path.join(tmp, "store"))
            commit = "abc1234"
            msha = "m_hash_1"
            grev = "rev_1"
            gset = store.default_grader_settings()

            acc1 = st.put_blob("# Setting\n\nAccount 1 prose.\n")
            ctx = st.put_blob("")
            reb1 = st.put_blob("import RoundTrip.Context.ModA\n-- attempt 1\n")
            reb2 = st.put_blob("import RoundTrip.Context.ModA\n-- attempt 2\n")

            # Attempt 1 gets D1 correct, D2 wrong; Attempt 2 gets D1 wrong, D2 correct.
            # Neither covers the module (no unioning across attempts!).
            jk1 = store.judgment_key(commit, msha, reb1, grev, gset)
            st.put_judgment(jk1, {
                "project_commit": commit, "module": "ModA", "module_sha256": msha,
                "rebuild_sha256": reb1, "grader_revision": grev, "grader_settings": gset,
                "admitted": True, "failure_code": "E6", "kernel_rejected": [],
                "outcomes": {"correct": 1, "wrong": 1, "not_decided": 0},
                "declarations": [
                    {"name": "ModA.d1", "kind": "theorem", "outcome": "correct",
                     "statement_pass": True, "kernel_pass": True, "full_pass": True, "rebuild_sha256": reb1},
                    {"name": "ModA.d2", "kind": "theorem", "outcome": "wrong",
                     "statement_pass": False, "kernel_pass": False, "full_pass": False,
                     "status": "mismatch", "rebuild_sha256": reb1},
                ],
            })
            jk2 = store.judgment_key(commit, msha, reb2, grev, gset)
            st.put_judgment(jk2, {
                "project_commit": commit, "module": "ModA", "module_sha256": msha,
                "rebuild_sha256": reb2, "grader_revision": grev, "grader_settings": gset,
                "admitted": True, "failure_code": None, "kernel_rejected": [],
                "outcomes": {"correct": 1, "wrong": 0, "not_decided": 1},
                "declarations": [
                    {"name": "ModA.d1", "kind": "theorem", "outcome": "not_decided",
                     "statement_pass": False, "kernel_pass": False, "full_pass": False,
                     "status": "mismatch", "note": "budget ran out", "rebuild_sha256": reb2},
                    {"name": "ModA.d2", "kind": "theorem", "outcome": "correct",
                     "statement_pass": True, "kernel_pass": True, "full_pass": True, "rebuild_sha256": reb2},
                ],
            })
            for idx, (rk, jk, outc) in enumerate([
                (reb1, jk1, {"correct": 1, "wrong": 1, "not_decided": 0}),
                (reb2, jk2, {"correct": 1, "wrong": 0, "not_decided": 1}),
            ], start=1):
                st.record_attempt({
                    "project_commit": commit, "module": "ModA", "module_sha256": msha,
                    "sample": 1, "reformalize_sample": idx, "context_mode": "signatures",
                    "informalizer": "writer-m", "reformalizer": "reader-m",
                    "account_sha256": acc1, "context_sha256": ctx, "rebuild_sha256": rk,
                    "gate": {"admissible": True}, "judgment_key": jk, "outcomes": outc, "verified": False,
                })

            statuses = st.resolve_module_verifications(
                project_commit=commit, module_hashes={"ModA": msha},
                grader_rev=grev, grader_settings=gset,
            )
            self.assertFalse(statuses["ModA"]["verified"])

            # Optional human prose review is stored separately
            st.record_review(account_sha256=acc1, module="ModA", reviewer="dial481",
                             verdict="approved", notes="Clean mathematical prose.")

            # Strict export skips unverified modules; partial export applies 3A (correct vs undecided vs wrong)
            strict_out = os.path.join(tmp, "export_strict")
            b_strict = st.export_qed_codex(
                strict_out, project_commit=commit, grader_rev=grev, grader_settings=gset,
                module_hashes={"ModA": msha}, only_fully_verified=True,
            )
            self.assertEqual(b_strict["headline"]["modules_exported"], 0)

            part_out = os.path.join(tmp, "export_partial")
            b_part = st.export_qed_codex(
                part_out, project_commit=commit, grader_rev=grev, grader_settings=gset,
                module_hashes={"ModA": msha}, only_fully_verified=False,
            )
            self.assertEqual(b_part["headline"]["modules_exported"], 1)
            self.assertEqual(b_part["headline"]["declarations_verified"], 1)
            self.assertEqual(b_part["headline"]["declarations_undecided"], 1)
            self.assertEqual(b_part["headline"]["declarations_wrong"], 0)
            mod_rec = json.loads(Path(part_out, "modules", "ModA.json").read_text(encoding="utf-8"))
            self.assertEqual(len(mod_rec["verified_declarations"]), 1)
            self.assertEqual(len(mod_rec["undecided_declarations"]), 1)
            self.assertEqual(len(mod_rec["human_reviews"]), 1)

    def test_chained_accounts_transitive_invalidation_and_grader_revision_filter(self):
        with tempfile.TemporaryDirectory() as tmp:
            st = store.Store(os.path.join(tmp, "store"))
            commit = "commit_chain"
            gset = store.default_grader_settings()
            graph = {"Base": [], "Mid": ["Base"], "Top": ["Mid"]}
            mhashes = {"Base": "h_base", "Mid": "h_mid", "Top": "h_top"}

            acc_shas = {}
            reb_shas = {}
            for m in ("Base", "Mid", "Top"):
                acc_shas[m] = st.put_blob(f"Account for {m}")
                reb_shas[m] = st.put_blob(f"import RoundTrip.Context.{m}\n")
                jk_v1 = store.judgment_key(commit, mhashes[m], reb_shas[m], "rev_v1", gset)
                st.put_judgment(jk_v1, {
                    "project_commit": commit, "module": m, "module_sha256": mhashes[m],
                    "rebuild_sha256": reb_shas[m], "grader_revision": "rev_v1", "grader_settings": gset,
                    "admitted": True, "failure_code": None, "kernel_rejected": [],
                    "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                    "declarations": [{
                        "name": f"{m}.thm", "kind": "theorem", "outcome": "correct",
                        "statement_pass": True, "kernel_pass": True, "full_pass": True,
                        "rebuild_sha256": reb_shas[m],
                    }],
                })

            st.record_attempt({
                "project_commit": commit, "module": "Base", "module_sha256": "h_base",
                "sample": 1, "reformalize_sample": 1, "context_mode": "accounts",
                "imported_account_hashes": {},
                "account_sha256": acc_shas["Base"], "context_sha256": st.put_blob(""),
                "rebuild_sha256": reb_shas["Base"], "gate": {"admissible": True},
                "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0}, "verified": True,
            })
            st.record_attempt({
                "project_commit": commit, "module": "Mid", "module_sha256": "h_mid",
                "sample": 1, "reformalize_sample": 1, "context_mode": "accounts",
                "imported_account_hashes": {"Base": acc_shas["Base"]},
                "account_sha256": acc_shas["Mid"], "context_sha256": st.put_blob(""),
                "rebuild_sha256": reb_shas["Mid"], "gate": {"admissible": True},
                "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0}, "verified": True,
            })
            st.record_attempt({
                "project_commit": commit, "module": "Top", "module_sha256": "h_top",
                "sample": 1, "reformalize_sample": 1, "context_mode": "accounts",
                "imported_account_hashes": {"Mid": acc_shas["Mid"]},
                "account_sha256": acc_shas["Top"], "context_sha256": st.put_blob(""),
                "rebuild_sha256": reb_shas["Top"], "gate": {"admissible": True},
                "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0}, "verified": True,
            })

            # Under rev_v1, all 3 are verified.
            s1 = st.resolve_module_verifications(
                project_commit=commit, module_hashes=mhashes, grader_rev="rev_v1",
                grader_settings=gset, import_graph=graph, context_mode="accounts",
            )
            self.assertTrue(all(s1[m]["verified"] for m in ("Base", "Mid", "Top")))

            # Under rev_v2 before regrading, 0 are verified (old revision judgments do not count).
            s_unregraded = st.resolve_module_verifications(
                project_commit=commit, module_hashes=mhashes, grader_rev="rev_v2",
                grader_settings=gset, import_graph=graph, context_mode="accounts",
            )
            self.assertTrue(all(not s_unregraded[m]["verified"] for m in ("Base", "Mid", "Top")))

            # Suppose rev_v2 overturns Base, while Mid and Top still pass their local rebuild check.
            # Both Mid (direct) and Top (indirect) MUST be invalidated!
            for m, pass_flag in (("Base", False), ("Mid", True), ("Top", True)):
                jk_v2 = store.judgment_key(commit, mhashes[m], reb_shas[m], "rev_v2", gset)
                st.put_judgment(jk_v2, {
                    "project_commit": commit, "module": m, "module_sha256": mhashes[m],
                    "rebuild_sha256": reb_shas[m], "grader_revision": "rev_v2", "grader_settings": gset,
                    "admitted": True, "failure_code": None if pass_flag else "E6", "kernel_rejected": [],
                    "outcomes": {"correct": 1 if pass_flag else 0, "wrong": 0 if pass_flag else 1, "not_decided": 0},
                    "declarations": [{
                        "name": f"{m}.thm", "kind": "theorem",
                        "outcome": "correct" if pass_flag else "wrong",
                        "statement_pass": pass_flag, "kernel_pass": pass_flag, "full_pass": pass_flag,
                        "rebuild_sha256": reb_shas[m],
                    }],
                })
            s2 = st.resolve_module_verifications(
                project_commit=commit, module_hashes=mhashes, grader_rev="rev_v2",
                grader_settings=gset, import_graph=graph, context_mode="accounts",
            )
            self.assertFalse(s2["Base"]["verified"])
            self.assertFalse(s2["Mid"]["verified"])
            self.assertTrue(s2["Mid"]["attempts"][0]["invalidated"])
            self.assertFalse(s2["Top"]["verified"])
            self.assertTrue(s2["Top"]["attempts"][0]["invalidated"])

    def test_store_and_client_world_readable_modes_under_restrictive_umask(self):
        import stat
        with tempfile.TemporaryDirectory() as tmp:
            old_umask = os.umask(0o077)
            try:
                st = store.Store(os.path.join(tmp, "store"))
                sha = st.put_blob("blob content")
                blob_path = Path(st.blobs_dir, sha[:2], sha)
                self.assertEqual(stat.S_IMODE(blob_path.stat().st_mode), 0o644)

                st.put_account("acc_key_1", {"module": "ModA", "account_sha256": sha})
                acc_path = Path(st.accounts_dir, "acc_key_1.json")
                self.assertEqual(stat.S_IMODE(acc_path.stat().st_mode), 0o644)

                st.put_judgment("judg_key_1", {
                    "admitted": True, "failure_code": None, "kernel_rejected": [], "declarations": [],
                })
                judg_path = Path(st.judgments_dir, "judg_key_1.json")
                self.assertEqual(stat.S_IMODE(judg_path.stat().st_mode), 0o644)

                st.record_attempt({"module": "ModA", "account_sha256": sha})
                self.assertEqual(stat.S_IMODE(Path(st.attempts_path).stat().st_mode), 0o644)

                st.record_review(account_sha256=sha, module="ModA", reviewer="dial481", verdict="approved")
                self.assertEqual(stat.S_IMODE(Path(st.reviews_path).stat().st_mode), 0o644)

                ledger_file = Path(tmp) / "call_row.json"
                client.durable_write(ledger_file, {"state": "complete", "cost_usd": "0"})
                self.assertEqual(stat.S_IMODE(ledger_file.stat().st_mode), 0o644)
            finally:
                os.umask(old_umask)

    def test_multi_writer_export_qed_codex(self):
        with tempfile.TemporaryDirectory() as tmp:
            st = store.Store(os.path.join(tmp, "store"))
            commit = "commit_multi"
            msha_a = "m_hash_a"
            msha_b = "m_hash_b"
            grev = "rev_1"
            gset = store.default_grader_settings()
            ctx = st.put_blob("")

            def mk_decls(mod, rsha, statuses):
                out = []
                for idx, ok in enumerate(statuses, start=1):
                    out.append({
                        "name": f"{mod}.d{idx}",
                        "kind": "theorem",
                        "outcome": "correct" if ok else "wrong",
                        "statement_pass": ok,
                        "kernel_pass": ok,
                        "full_pass": ok,
                        "rebuild_sha256": rsha,
                    })
                return out

            def add_attempt(mod, msha, model, sample, statuses, account_text):
                asha = st.put_blob(account_text)
                rsha = st.put_blob(f"-- {mod} {model} {sample}\n")
                jk = store.judgment_key(commit, msha, rsha, grev, gset)
                correct_cnt = sum(1 for x in statuses if x)
                wrong_cnt = len(statuses) - correct_cnt
                all_ok = wrong_cnt == 0
                st.put_judgment(jk, {
                    "project_commit": commit, "module": mod, "module_sha256": msha,
                    "rebuild_sha256": rsha, "grader_revision": grev, "grader_settings": gset,
                    "admitted": True, "failure_code": None if all_ok else "E6", "kernel_rejected": [],
                    "outcomes": {"correct": correct_cnt, "wrong": wrong_cnt, "not_decided": 0},
                    "declarations": mk_decls(mod, rsha, statuses),
                })
                st.record_attempt({
                    "project_commit": commit, "module": mod, "module_sha256": msha,
                    "sample": sample, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": model, "reformalizer": "reader-m",
                    "account_sha256": asha, "context_sha256": ctx, "rebuild_sha256": rsha,
                    "gate": {"admissible": True}, "judgment_key": jk,
                    "outcomes": {"correct": correct_cnt, "wrong": wrong_cnt, "not_decided": 0},
                    "verified": all_ok,
                })
                return asha

            # ModA: model-1 has 2 verified attempts (should export only 1st), model-2 has 1 verified attempt.
            a1_1 = add_attempt("ModA", msha_a, "anthropic/claude-sonnet-5-5", 1, [True, True], "# Setting\n\nModel 1 v1.\n")
            add_attempt("ModA", msha_a, "Claude Sonnet 5.5", 2, [True, True], "# Setting\n\nModel 1 v2.\n")
            a2 = add_attempt("ModA", msha_a, "google/gemini-4-hydrogen", 1, [True, True], "# Setting\n\nModel 2 v1.\n")

            out_strict = os.path.join(tmp, "export_multi_strict")
            b_strict = st.export_qed_codex(
                out_strict, project_commit=commit, grader_rev=grev, grader_settings=gset,
                module_hashes={"ModA": msha_a}, only_fully_verified=True,
            )
            self.assertEqual(b_strict["headline"]["modules_exported"], 1)
            self.assertEqual(b_strict["headline"]["accounts_exported"], 2)
            self.assertEqual(b_strict["headline"]["modules_fully_verified"], 1)
            self.assertEqual(b_strict["headline"]["declarations_verified"], 2)
            self.assertEqual(b_strict["headline"]["declarations_total"], 2)
            self.assertEqual(len(b_strict["modules"]), 2)
            self.assertEqual(b_strict["modules"][0]["account_path"], "modules/ModA.md")
            self.assertEqual(b_strict["modules"][0]["account_sha256"], a1_1)
            self.assertEqual(b_strict["modules"][1]["account_path"], "modules/ModA--gemini-4-hydrogen.md")
            self.assertEqual(b_strict["modules"][1]["account_sha256"], a2)
            self.assertTrue((Path(out_strict) / "modules" / "ModA.md").is_file())
            self.assertTrue((Path(out_strict) / "modules" / "ModA.json").is_file())
            self.assertTrue((Path(out_strict) / "modules" / "ModA--gemini-4-hydrogen.md").is_file())
            self.assertTrue((Path(out_strict) / "modules" / "ModA--gemini-4-hydrogen.json").is_file())

            # all_models=False preserves single-winner output
            out_single = os.path.join(tmp, "export_single")
            b_single = st.export_qed_codex(
                out_single, project_commit=commit, grader_rev=grev, grader_settings=gset,
                module_hashes={"ModA": msha_a}, only_fully_verified=True, all_models=False,
            )
            self.assertEqual(b_single["headline"]["modules_exported"], 1)
            self.assertEqual(b_single["headline"]["accounts_exported"], 1)
            self.assertEqual(len(b_single["modules"]), 1)

            # Partial export: ModB has model-a (1/2), model-b (1/2), model-c (0/2) -> exports 2 accounts for 1 module
            add_attempt("ModB", msha_b, "vendor/model-a", 1, [True, False], "# Setting\n\nModB A.\n")
            add_attempt("ModB", msha_b, "vendor/model-b", 1, [False, True], "# Setting\n\nModB B.\n")
            add_attempt("ModB", msha_b, "vendor/model-c", 1, [False, False], "# Setting\n\nModB C.\n")
            out_part = os.path.join(tmp, "export_multi_part")
            b_part = st.export_qed_codex(
                out_part, project_commit=commit, grader_rev=grev, grader_settings=gset,
                module_hashes={"ModB": msha_b}, only_fully_verified=False,
            )
            self.assertEqual(b_part["headline"]["modules_exported"], 1)
            self.assertEqual(b_part["headline"]["accounts_exported"], 2)
            self.assertEqual(b_part["headline"]["declarations_verified"], 1)
            self.assertEqual(b_part["headline"]["declarations_total"], 2)
            self.assertTrue((Path(out_part) / "modules" / "ModB.md").is_file())
            self.assertTrue((Path(out_part) / "modules" / "ModB--model-b.md").is_file())
            self.assertFalse((Path(out_part) / "modules" / "ModB--model-c.md").exists())


class ClientCapAndPrivacyTests(unittest.TestCase):
    def test_cap_blocks_before_opening_request_and_retains_in_flight(self):
        models = {
            "tiny": {
                "api": "openai",
                "key_env": "TEST_DUMMY_KEY",
                "max_input_tokens": 10000,
                "max_output_tokens": 5000,
                "input_usd_per_million": "10.00",
                "output_usd_per_million": "30.00",
            }
        }
        with tempfile.TemporaryDirectory() as tmp:
            # Worst-case Input(10k * $10/1M = $0.10) + Output(5k * $30/1M = $0.15) = $0.25 > $0.05 cap -> halts before HTTP!
            c = client.Client(models, Decimal("0.05"), tmp, {"informalize": "h1"},
                              credentials={"TEST_DUMMY_KEY": "dummy"})
            with self.assertRaises(ValueError) as ctx:
                c.call("tiny", [{"role": "user", "content": "hello"}], Path(tmp) / "c1.json")
            self.assertIn("cap", str(ctx.exception))

            # Simulated interrupted in_flight reservation is retained on resume
            (Path(tmp) / "inflight.json").write_text(json.dumps({
                "state": "in_flight", "api": "openai", "reserved_usd": "0.18",
            }))
            c2 = client.Client(models, Decimal("0.35"), tmp, {"informalize": "h1"},
                               credentials={"TEST_DUMMY_KEY": "dummy"})
            spent, reserved = c2.totals()
            self.assertEqual(spent, Decimal("0"))
            self.assertEqual(reserved, Decimal("0.18"))
            # $0.18 reserved + $0.25 next worst-case = $0.43 > $0.35 cap -> blocked before HTTP!
            with self.assertRaises(ValueError):
                c2.call("tiny", [{"role": "user", "content": "hello"}], Path(tmp) / "c2.json")

    def test_published_privacy_and_zero_self_attribution(self):
        import getpass
        import socket

        repo = prompts.REPO_ROOT
        proc = subprocess.run(["git", "-C", repo, "ls-files", "-z"], check=True, capture_output=True)
        files = [f.decode("utf-8") for f in proc.stdout.split(b"\0") if f]
        parent_dir = str(Path(repo).resolve().parent).rstrip("/") + "/"
        cur_user = getpass.getuser()
        cur_host = socket.gethostname()

        dynamic_patterns = [re.compile(re.escape(parent_dir))]
        if cur_user and len(cur_user) >= 3 and cur_user not in ("root", "git", "runner", "ubuntu"):
            dynamic_patterns.append(re.compile(r"\b" + re.escape(cur_user) + r"\b"))
        if cur_host and len(cur_host) >= 4 and cur_host not in ("localhost",):
            dynamic_patterns.append(re.compile(r"\b" + re.escape(cur_host) + r"\b"))

        ipv4_re = re.compile(r"\b(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)(?:\.(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)){3}\b")
        static_patterns = [
            re.compile(r"/Users/[A-Za-z0-9._-]+"),
            re.compile(r"/home/[A-Za-z0-9._-]+"),
            re.compile(r"(?i)co-authored-by:"),
            re.compile(r"(?i)generated[- ]by:"),
            re.compile(r"sk-[A-Za-z0-9]{20,}"),
            re.compile(r"AIza[0-9A-Za-z_-]{30,}"),
            re.compile(r"gh[pousr]_[A-Za-z0-9]{20,}"),
        ]

        for rel in files:
            raw = Path(repo, rel).read_text(encoding="utf-8", errors="replace")
            for pat in dynamic_patterns:
                m = pat.search(raw)
                self.assertIsNone(m, f"Host environment leak in {rel}: {m.group(0) if m else ''}")
            for ip_m in ipv4_re.finditer(raw):
                ip = ip_m.group(0)
                if ip not in ("127.0.0.1", "0.0.0.0"):
                    self.fail(f"IPv4 address leak in {rel}: {ip}")
            if rel in ("AGENTS.md", "tests/test_unit.py"):
                continue
            for pat in static_patterns:
                m = pat.search(raw)
                self.assertIsNone(m, f"Forbidden pattern {pat.pattern} found in {rel}: {m.group(0) if m else ''}")



class DeskWorkerTests(unittest.TestCase):
    def test_grader_revision_matches_gate0_report(self):
        from dragoman import grade
        self.assertEqual(grade.grader_version(), "4193f440a716e6c6")

    def test_readme_cli_examples_parse_against_build_parser(self):
        import shlex
        from dragoman import cli

        parser = cli.build_parser()
        readme = Path(prompts.REPO_ROOT, "README.md").read_text(encoding="utf-8")
        block = readme.split("```bash\n", 1)[1].split("```", 1)[0]
        checked = 0
        for raw in block.splitlines():
            line = raw.strip()
            if not line.startswith("dragoman "):
                continue
            cleaned = re.sub(r"\[--focus[^\]]*\]", "", line)
            cleaned = cleaned.replace("[--mathlib-cache]", "--mathlib-cache")
            cleaned = re.sub(r"\[(--packages-config\s+<[^>]+>)\]", r"\1", cleaned)
            cleaned = re.sub(r"<[^>]+>", "dummy", cleaned)
            argv = shlex.split(cleaned)[1:]
            ns = parser.parse_args(argv)
            self.assertIsNotNone(ns.func)
            checked += 1
        self.assertEqual(checked, 11)

    def test_desk_lease_cap_replay_anticopy_and_strike_cooldown(self):
        import http.server
        import threading
        import urllib.error
        import urllib.request
        from dragoman import desk

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            (proj_root / "ModA.lean").write_text(
                "theorem foo (a b c d e f g h : Nat) : a + b + c + d = d + c + b + a := by omega\n",
                encoding="utf-8",
            )
            in_dir = Path(tmp) / "in_ModA"
            in_dir.mkdir()
            (in_dir / "declarations.txt").write_text("D1. ModA.foo (theorem)\n", encoding="utf-8")
            (in_dir / "context.txt").write_text("", encoding="utf-8")
            (in_dir / "source.txt").write_text("theorem foo : True := trivial\n", encoding="utf-8")
            tpath = Path(tmp) / "targets_ModA.json"
            tpath.write_text(json.dumps({"targets": [{"name": "ModA.foo", "kind": "theorem"}]}), encoding="utf-8")

            class DummyProj:
                name = "riemann-hypothesis"
                root = str(proj_root)
                commit = "4" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            prep = {
                "ModA": {
                    "module": "ModA",
                    "path": "ModA.lean",
                    "sha256": "a" * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, "ctx.lean"),
                }
            }
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=tmp, work_dir=tmp,
                prepared_map=prep, ordered_modules=["ModA"], st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                max_active_per_ip=1, strike_limit=2, cooldown_seconds=3600, min_account_bytes=40,
            )
            # Non-loopback and IPv6 literal bind must fail
            with self.assertRaises(ValueError):
                desk.serve_desk(dstate, host="0.0.0.0", port=8815)
            with self.assertRaises(ValueError):
                desk.serve_desk(dstate, host="::1", port=8815)

            # Type confusion payloads return 400 cleanly instead of raising TypeError
            self.assertEqual(dstate.lease_next(ip_hash=[], package="riemann-hypothesis", informalizer_model="claude-opus-5-5")[0], 400)
            self.assertEqual(dstate.prescreen_and_enqueue([])[0], 400)
            self.assertEqual(dstate.prescreen_and_enqueue({"lease_id": [], "ip_hash": "ip1", "module": "ModA", "informalizer_model": "m-1", "account_markdown": "x"})[0], 400)
            self.assertEqual(dstate.status_for([])[0], 400)

            code1, lease1 = dstate.lease_next(ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(code1, 200)
            # Second concurrent lease from same IP hits max_active_per_ip=1 -> 429
            code2, _ = dstate.lease_next(ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(code2, 429)

            # Missing target declaration `ModA.foo` rejected synchronously at $0
            missing_decl_md = "# Setting\n\nWe state the main commutativity identity for four natural numbers.\n"
            c_miss, _ = dstate.prescreen_and_enqueue({
                "lease_id": lease1["lease_id"], "ip_hash": "ip1", "module": "ModA",
                "informalizer_model": "claude-opus-5-5", "account_markdown": missing_decl_md,
            })
            self.assertEqual(c_miss, 400)

            # Copied source tokens (> 12) rejected synchronously at $0
            copied_md = "# Setting\n\nFor `ModA.foo`: theorem foo (a b c d e f g h : Nat) : a + b + c + d = d + c + b + a in Lean.\n"
            c_copy, _ = dstate.prescreen_and_enqueue({
                "lease_id": lease1["lease_id"], "ip_hash": "ip1", "module": "ModA",
                "informalizer_model": "claude-opus-5-5", "account_markdown": copied_md,
            })
            self.assertEqual(c_copy, 400)

            valid_md = "# Setting\n\nSection D1 states `ModA.foo`, establishing commutativity of a four-term natural sum.\n"
            c_ok, sub = dstate.prescreen_and_enqueue({
                "lease_id": lease1["lease_id"], "ip_hash": "ip1", "module": "ModA",
                "informalizer_model": "claude-opus-5-5", "account_markdown": valid_md,
            })
            self.assertEqual(c_ok, 202)
            self.assertEqual(sub["status"], "queued")

            # While job is still queued, same IP cannot lease another module (in-flight burst guard!)
            c_burst, _ = dstate.lease_next(ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(c_burst, 429)

            # A second IP also gets 429 (not a duplicate lease on ModA!) while ModA is already busy
            c_dup, _ = dstate.lease_next(ip_hash="ip2", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(c_dup, 429)

            # Once ModA reaches max_attempts_per_module, it is retired with 404 rather than re-leased forever
            dstate.submissions.clear()
            for idx in range(dstate.max_attempts_per_module):
                st.record_attempt({
                    "project_commit": DummyProj.commit, "module": "ModA", "module_sha256": "a" * 64,
                    "sample": idx + 1, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": "claude-opus-5-5", "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                    "account_sha256": str(idx) * 64, "context_sha256": "c" * 64, "rebuild_sha256": "b" * 64,
                    "judgment_key": "j" * 32, "outcomes": {"correct": 0, "wrong": 0, "not_decided": 1},
                    "verified": False,
                })
            c_cap, _ = dstate.lease_next(ip_hash="ip2", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(c_cap, 404)

            # Replaying consumed lease_id -> 409
            c_rep, _ = dstate.prescreen_and_enqueue({
                "lease_id": lease1["lease_id"], "ip_hash": "ip1", "module": "ModA",
                "informalizer_model": "claude-opus-5-5", "account_markdown": valid_md + "\nExtra.\n",
            })
            self.assertEqual(c_rep, 409)

            # Partial unverified outcome does NOT reset strike count; two zero-correct outcomes cool down IP
            dstate.record_verification_outcome("ip1", 0, 2, verified=False)
            dstate.record_verification_outcome("ip1", 1, 2, verified=False)
            dstate.record_verification_outcome("ip1", 0, 2, verified=False)
            c_cool, _ = dstate.lease_next(ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-opus-5-5")
            self.assertEqual(c_cool, 429)

            # HTTP handler rejects non-object JSON (e.g. `[]`) with 400 cleanly
            srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), desk.make_handler(dstate))
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                req = urllib.request.Request(
                    f"http://127.0.0.1:{srv.server_address[1]}/internal/lease",
                    data=b"[]",
                    headers={"Authorization": "Bearer sec", "Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as herr:
                    urllib.request.urlopen(req, timeout=5)
                self.assertEqual(herr.exception.code, 400)
            finally:
                srv.shutdown()
                srv.server_close()

    def test_desk_jit_compiles_challenge_olean_for_theorem_anchor(self):
        from unittest import mock
        from dragoman import desk, store

        with tempfile.TemporaryDirectory() as tmp:
            st = store.Store(os.path.join(tmp, "store"))
            proj_root = os.path.join(tmp, "proj")
            os.makedirs(proj_root, exist_ok=True)
            with open(os.path.join(proj_root, "ModA.lean"), "w", encoding="utf-8") as f:
                f.write("theorem foo (a : Nat) : a = a := rfl\n")

            in_dir = os.path.join(tmp, "inputs")
            os.makedirs(in_dir, exist_ok=True)
            with open(os.path.join(in_dir, "context.txt"), "w", encoding="utf-8") as f:
                f.write("-- ctx\n")

            tjson_path = os.path.join(tmp, "targets.json")
            with open(tjson_path, "w", encoding="utf-8") as f:
                json.dump({
                    "targets": [{
                        "name": "ModA.foo", "kind": "theorem", "compiled_kind": "theorem",
                        "line": 1, "column": 0, "end_line": 1, "end_column": 36,
                    }],
                    "private": [],
                }, f)

            hbuild = os.path.join(tmp, "harness-build")
            ctx_olean = os.path.join(hbuild, "lib", "lean", "RoundTrip", "Context", "ModA.olean")
            os.makedirs(os.path.dirname(ctx_olean), exist_ok=True)
            with open(ctx_olean, "wb") as f:
                f.write(b"ok")

            class DummyProj:
                name = "riemann-hypothesis"
                root = proj_root
                commit = "40e56bab026552e089d7afcfeff08d2defb9c005"
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            class DummyClient:
                cap = 2
                models = {}
                def totals(self):
                    return (0, 0)
                def call(self, model, msgs, call_path):
                    return {"content": "```lean\ntheorem foo (a : Nat) : a = a := rfl\n```\n", "served_model": model}

            prep = {
                "ModA": {
                    "item": "ModA",
                    "module": "ModA",
                    "path": "ModA.lean",
                    "sha256": "a" * 64,
                    "anchor": "ModA.foo",
                    "targets_path": tjson_path,
                    "inputs_dir": in_dir,
                    "context_lean_path": os.path.join(tmp, "harness", "RoundTrip", "Context", "ModA.lean"),
                    "challenge_lean_path": None,
                    "harness_root": os.path.join(tmp, "harness"),
                    "harness_build_dir": hbuild,
                    "targets_count": 1,
                }
            }
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun="/bin/true",
                work_dir=os.path.join(tmp, "work"), prepared_map=prep, ordered_modules=["ModA"],
                st=st, client_obj=DummyClient(), reformalizer="deepseek/deepseek-v4.1-flash-1017",
                origin_secret="sec", comparator_dir=os.path.join(tmp, "comp"),
            )

            compiled_mods = []
            def fake_compile(proj, tc, bdir, hroot, mod_name, src_path, orig_mod, **kw):
                compiled_mods.append(mod_name)
                rel = mod_name.replace(".", os.sep)
                out_olean = os.path.join(bdir, "lib", "lean", rel + ".olean")
                os.makedirs(os.path.dirname(out_olean), exist_ok=True)
                with open(out_olean, "wb") as f:
                    f.write(b"olean")
                return {"exit_code": 0, "errors": [], "warnings": 0}

            def fake_grade(proj, tc, tools, lr, wdir, pitem, cands, odir, **kw):
                chal = os.path.join(pitem["harness_build_dir"], "lib", "lean", "RoundTrip", "Challenge", "ModA.olean")
                self.assertTrue(os.path.exists(chal))
                return ({
                    "desk": {
                        "admitted": True, "failure_code": None, "detail": None,
                        "clean_compile": True, "errors": 0, "header_mismatch": False,
                        "kernel_rejected": [], "comparator_strict": {"result": "pass"},
                        "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                        "statement_pass": True, "kernel_pass": True, "full_pass": True,
                        "targets": [{
                            "label": "D1", "name": "ModA.foo", "kind": "theorem",
                            "outcome": "correct", "statement_pass": True, "kernel_pass": True,
                            "full_pass": True, "axioms": [],
                        }],
                    }
                }, {})

            with mock.patch("dragoman.inputs.compile_harness_lean", side_effect=fake_compile), \
                 mock.patch("dragoman.grade.grade_candidates", side_effect=fake_grade):
                dstate.submissions["sid-1"] = {"status": "queued", "module": "ModA", "ip_hash": "ip1"}
                dstate.process_one_job({
                    "submission_id": "sid-1", "ip_hash": "ip1", "module": "ModA",
                    "informalizer_model": "claude-sonnet-5-5", "contributor": "community",
                    "agent_harness": "cli", "account_markdown": "# Setting\n\n`ModA.foo` holds.\n",
                    "account_sha256": "b" * 64, "gate": {"admissible": True},
                })
                self.assertEqual(compiled_mods, ["RoundTrip.Challenge.ModA"])
                self.assertEqual(dstate.submissions["sid-1"]["status"], "complete")
                self.assertTrue(dstate.submissions["sid-1"]["verified"])

    def test_desk_multi_package_isolation_and_config(self):
        from unittest import mock
        from dragoman import cli, desk, store

        with tempfile.TemporaryDirectory() as tmp:
            def make_pkg_fixture(slug, commit_hex, lean_ver, decl_name):
                base = Path(tmp) / slug
                proj_dir = base / "proj"
                proj_dir.mkdir(parents=True)
                (proj_dir / "lean-toolchain").write_text(f"leanprover/lean4:{lean_ver}\n", encoding="utf-8")
                (proj_dir / "lakefile.toml").write_text(
                    f'name = "{slug}"\n[[lean_lib]]\nname = "ModShared"\nroots = ["ModShared"]\n',
                    encoding="utf-8",
                )
                (proj_dir / "ModShared.lean").write_text(
                    f"theorem {decl_name} (n : Nat) : n = n := rfl\n",
                    encoding="utf-8",
                )
                subprocess.run(["git", "init", "-q", str(proj_dir)], check=True)
                subprocess.run(["git", "-C", str(proj_dir), "config", "user.name", "dial481"], check=True)
                subprocess.run(
                    ["git", "-C", str(proj_dir), "config", "user.email", "248182468+dial481@users.noreply.github.com"],
                    check=True,
                )
                subprocess.run(["git", "-C", str(proj_dir), "add", "-A"], check=True)
                subprocess.run(["git", "-C", str(proj_dir), "commit", "-q", "-m", commit_hex], check=True)

                prep_dir = base / "prep"
                (prep_dir / "targets").mkdir(parents=True)
                (prep_dir / "inputs" / "ModShared").mkdir(parents=True)
                (prep_dir / "harness" / "RoundTrip" / "Context").mkdir(parents=True)
                full_decl = f"ModShared.{decl_name}"
                src_sha = grade.sha256_bytes((proj_dir / "ModShared.lean").read_bytes())
                (prep_dir / "targets" / "ModShared.json").write_text(json.dumps({
                    "item": "ModShared",
                    "module": "ModShared",
                    "path": "ModShared.lean",
                    "sha256": src_sha,
                    "anchor": None,
                    "targets": [{"label": "D1", "name": full_decl, "kind": "theorem", "compiled_kind": "theorem"}],
                    "private": [],
                }), encoding="utf-8")
                (prep_dir / "inputs" / "ModShared" / "declarations.txt").write_text(
                    f"D1. {full_decl} (theorem)\n", encoding="utf-8"
                )
                (prep_dir / "inputs" / "ModShared" / "context.txt").write_text("", encoding="utf-8")
                (prep_dir / "inputs" / "ModShared" / "source.txt").write_text(
                    f"theorem {decl_name} (n : Nat) : n = n := rfl\n", encoding="utf-8"
                )
                (prep_dir / "harness" / "RoundTrip" / "Context" / "ModShared.lean").write_text("", encoding="utf-8")
                (prep_dir / "inputs.json").write_text(json.dumps({"ModShared": {"owning_files": 0}}), encoding="utf-8")
                (prep_dir / "harness-files.json").write_text(
                    json.dumps({"ModShared": {"project_imports": 0}}), encoding="utf-8"
                )
                work_dir = base / "work"
                ctx_olean = work_dir / "harness-build" / "lib" / "lean" / "RoundTrip" / "Context" / "ModShared.olean"
                ctx_olean.parent.mkdir(parents=True)
                ctx_olean.write_bytes(b"olean")
                st_dir = base / "store"
                mfile = base / "modules.txt"
                mfile.write_text("ModShared\n", encoding="utf-8")
                return {
                    "proj": project.Project(str(proj_dir)),
                    "proj_dir": str(proj_dir),
                    "prep_dir": str(prep_dir),
                    "work_dir": str(work_dir),
                    "store_dir": str(st_dir),
                    "modules_file": str(mfile),
                    "tc_dir": str(base / "tc"),
                    "tools_dir": str(base / "tools"),
                    "decl": full_decl,
                }

            rh_fix = make_pkg_fixture("riemann-hypothesis", "rh-init", "v4.33.1", "rhThm")
            eth_fix = make_pkg_fixture("eth", "eth-init", "v4.33.0-rc2", "ethThm")

            cfg_path = Path(tmp) / "packages-config.json"
            cfg_path.write_text(json.dumps({
                "eth": {
                    "project": eth_fix["proj_dir"],
                    "prepared_dir": eth_fix["prep_dir"],
                    "store": eth_fix["store_dir"],
                    "work": eth_fix["work_dir"],
                    "modules_file": eth_fix["modules_file"],
                    "comparator": None,
                }
            }), encoding="utf-8")

            with mock.patch(
                "dragoman.cli.ensure_tools",
                return_value=(eth_fix["tc_dir"], eth_fix["tools_dir"]),
            ):
                extra = cli._load_extra_packages_config(str(cfg_path))
            self.assertIn("eth", extra)
            self.assertEqual(extra["eth"]["ordered_modules"], ["ModShared"])

            rh_store = store.Store(rh_fix["store_dir"])
            ledger_dir = Path(rh_store.root) / "calls"
            ledger_dir.mkdir(parents=True, exist_ok=True)

            class DummyClient:
                cap = Decimal("5.00")
                models = {}
                ledger = ledger_dir
                def totals(self):
                    return (Decimal("0"), Decimal("0"))
                def call(self, model, msgs, call_path):
                    self.assert_ledger(call_path)
                    return {"content": "```lean\ntheorem ok : True := trivial\n```\n", "served_model": model}
                def assert_ledger(self_, call_path):
                    self.assertEqual(Path(call_path).parent, ledger_dir)

            rh_prep = desk.load_prepared_dir(rh_fix["proj"], rh_fix["prep_dir"], rh_fix["work_dir"], ["ModShared"])
            dstate = desk.DeskState(
                project=rh_fix["proj"], tc_dir=rh_fix["tc_dir"], tools_dir=rh_fix["tools_dir"],
                landrun=os.devnull, work_dir=rh_fix["work_dir"], prepared_map=rh_prep,
                ordered_modules=["ModShared"], st=rh_store, client_obj=DummyClient(),
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                expected_package="riemann-hypothesis", extra_packages=extra, min_account_bytes=40,
            )

            # Unconfigured package returns 404
            self.assertEqual(
                dstate.lease_next(ip_hash="ip1", package="unknown-pkg", informalizer_model="claude-sonnet-5-5")[0],
                404,
            )

            # Leasing ModShared in riemann-hypothesis does NOT block ModShared in eth
            c_rh, l_rh = dstate.lease_next(
                ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-sonnet-5-5"
            )
            self.assertEqual(c_rh, 200)
            self.assertEqual(l_rh["package"], "riemann-hypothesis")
            self.assertEqual(l_rh["declarations"], [rh_fix["decl"]])

            c_eth, l_eth = dstate.lease_next(
                ip_hash="ip2", package="eth", informalizer_model="claude-sonnet-5-5"
            )
            self.assertEqual(c_eth, 200)
            self.assertEqual(l_eth["package"], "eth")
            self.assertEqual(l_eth["lean_version"], "v4.33.0-rc2")
            self.assertEqual(l_eth["declarations"], [eth_fix["decl"]])

            # Cross-package submission mismatch is rejected with 401 without consuming lease
            eth_md = (
                f"# Setting\n\nSection D1 states `{eth_fix['decl']}`, establishing reflexivity on natural numbers.\n"
            )
            c_mismatch, _ = dstate.prescreen_and_enqueue({
                "lease_id": l_eth["lease_id"],
                "ip_hash": "ip2",
                "package": "riemann-hypothesis",
                "module": "ModShared",
                "informalizer_model": "claude-sonnet-5-5",
                "account_markdown": eth_md,
            })
            self.assertEqual(c_mismatch, 401)

            c_sub, sub_eth = dstate.prescreen_and_enqueue({
                "lease_id": l_eth["lease_id"],
                "ip_hash": "ip2",
                "package": "eth",
                "module": "ModShared",
                "informalizer_model": "claude-sonnet-5-5",
                "account_markdown": eth_md,
            })
            self.assertEqual(c_sub, 202)
            self.assertEqual(sub_eth["package"], "eth")

            job_eth = dstate.work_queue.get_nowait()
            self.assertEqual(job_eth["package"], "eth")

            seen_grade_calls = []
            def fake_grade(proj, tc, tools, lr, wdir, pitem, cands, odir, **kw):
                seen_grade_calls.append((proj.commit, tc, tools, wdir))
                return ({
                    "desk": {
                        "admitted": True, "failure_code": None, "detail": None,
                        "clean_compile": True, "errors": 0, "header_mismatch": False,
                        "kernel_rejected": [], "comparator_strict": None,
                        "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                        "statement_pass": True, "kernel_pass": True, "full_pass": True,
                        "targets": [{
                            "label": "D1", "name": eth_fix["decl"], "kind": "theorem",
                            "outcome": "correct", "statement_pass": True, "kernel_pass": True,
                            "full_pass": True, "axioms": [],
                        }],
                    }
                }, {})

            with mock.patch("dragoman.grade.grade_candidates", side_effect=fake_grade):
                dstate.process_one_job(job_eth)

            self.assertEqual(len(seen_grade_calls), 1)
            self.assertEqual(seen_grade_calls[0][:3], (eth_fix["proj"].commit, eth_fix["tc_dir"], eth_fix["tools_dir"]))
            self.assertTrue(seen_grade_calls[0][3].startswith(eth_fix["work_dir"]))
            self.assertEqual(len(rh_store.all_attempts()), 0)
            eth_attempts = extra["eth"]["store"].all_attempts()
            self.assertEqual(len(eth_attempts), 1)
            self.assertEqual(eth_attempts[0]["package"], "eth")
            self.assertTrue(eth_attempts[0]["verified"])

    def test_desk_two_tier_model_diversity_queue(self):
        from dragoman import desk, store

        self.assertEqual(desk._model_key("anthropic/claude-sonnet-5-5"), "claude-sonnet-5-5")
        self.assertEqual(desk._model_key("openrouter/anthropic/claude-sonnet-5-5"), "claude-sonnet-5-5")
        self.assertEqual(desk._model_key("Claude Sonnet 5.5"), "claude-sonnet-5-5")
        self.assertEqual(desk._model_key("google/gemini-4-hydrogen"), "gemini-4-hydrogen")
        self.assertEqual(desk._model_key("vendor/"), "")
        self.assertEqual(desk._model_key("///"), "")

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            prep = {}
            for m in ("ModA", "ModB"):
                (proj_root / f"{m}.lean").write_text(f"theorem {m}_thm : True := trivial\n", encoding="utf-8")
                in_dir = Path(tmp) / f"in_{m}"
                in_dir.mkdir()
                (in_dir / "declarations.txt").write_text(f"D1. {m}.thm (theorem)\n", encoding="utf-8")
                (in_dir / "context.txt").write_text("", encoding="utf-8")
                (in_dir / "source.txt").write_text("theorem thm : True := trivial\n", encoding="utf-8")
                tpath = Path(tmp) / f"targets_{m}.json"
                tpath.write_text(
                    json.dumps({"targets": [{"name": f"{m}.thm", "kind": "theorem"}]}), encoding="utf-8"
                )
                prep[m] = {
                    "module": m,
                    "path": f"{m}.lean",
                    "sha256": ("a" if m == "ModA" else "b") * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, f"ctx_{m}.lean"),
                }

            class DummyProj:
                name = "eth"
                root = str(proj_root)
                commit = "e" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=os.devnull, work_dir=tmp,
                prepared_map=prep, ordered_modules=["ModA", "ModB"], st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                expected_package="eth", max_attempts_per_module=3, max_verified_models_per_module=3,
            )

            # Empty/punctuation model key rejected with 400
            self.assertEqual(dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="---")[0], 400)
            # Overlong / invalid-type lease_next parameters rejected with 400 symmetrically with prescreen_and_enqueue
            self.assertEqual(dstate.lease_next(ip_hash="x" * 129, package="eth", informalizer_model="m1")[0], 400)
            self.assertEqual(dstate.lease_next(ip_hash="ip1", package="x" * 129, informalizer_model="m1")[0], 400)
            self.assertEqual(dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="x" * 129)[0], 400)
            self.assertEqual(
                dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="m1", contributor="x" * 65)[0], 400
            )
            self.assertEqual(
                dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="m1", agent_harness="x" * 129)[0], 400
            )
            self.assertEqual(
                dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="m1", contributor=123)[0], 400
            )

            # ModA verified by anthropic/claude-sonnet-5-5; ModB still unverified -> Tier 0 serves ModB first!
            st.record_attempt({
                "project_commit": DummyProj.commit, "package": "eth", "module": "ModA", "module_sha256": "a" * 64,
                "sample": 1, "reformalize_sample": 1, "context_mode": "signatures",
                "informalizer": "anthropic/claude-sonnet-5-5", "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                "account_sha256": "1" * 64, "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                "judgment_key": "j" * 32, "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                "verified": True,
            })
            c1, l1 = dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="google/gemini-4-hydrogen")
            self.assertEqual(c1, 200)
            self.assertEqual(l1["module"], "ModB")
            dstate.leases.clear()

            # Two failed attempts on ModB by claude-sonnet-5-5 block a 3rd attempt by Claude Sonnet 5.5
            # (and Claude Sonnet 5.5 already verified ModA, so Claude Sonnet 5.5 gets 404!),
            # while gemini-4-hydrogen still gets ModB's 3rd Tier-0 slot!
            for idx in range(2):
                st.record_attempt({
                    "project_commit": DummyProj.commit, "package": "eth", "module": "ModB", "module_sha256": "b" * 64,
                    "sample": idx + 1, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": "anthropic/claude-sonnet-5-5", "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                    "account_sha256": f"{idx + 2}" * 64, "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                    "judgment_key": "j" * 32, "outcomes": {"correct": 0, "wrong": 1, "not_decided": 0},
                    "verified": False,
                })
            c_sonnet_blocked, _ = dstate.lease_next(ip_hash="ip2", package="eth", informalizer_model="Claude Sonnet 5.5")
            self.assertEqual(c_sonnet_blocked, 404)

            c_gem_tier0, l_gem0 = dstate.lease_next(
                ip_hash="ip3", package="eth", informalizer_model="google/gemini-4-hydrogen"
            )
            self.assertEqual(c_gem_tier0, 200)
            self.assertEqual(l_gem0["module"], "ModB")
            dstate.leases.clear()

            # Gemini verifies ModB -> now BOTH ModA (by claude) and ModB (by gemini) have 1 verified model (Tier 1!).
            st.record_attempt({
                "project_commit": DummyProj.commit, "package": "eth", "module": "ModB", "module_sha256": "b" * 64,
                "sample": 3, "reformalize_sample": 1, "context_mode": "signatures",
                "informalizer": "google/gemini-4-hydrogen", "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                "account_sha256": "4" * 64, "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                "judgment_key": "j" * 32, "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                "verified": True,
            })

            # Claude Sonnet 5.5 already verified ModA AND already has model_attempts > 0 on ModB -> 404!
            self.assertEqual(
                dstate.lease_next(ip_hash="ip2", package="eth", informalizer_model="Claude Sonnet 5.5")[0],
                404,
            )
            # Gemini already verified ModB, so Tier 1 gives Gemini ModA for a 2nd-model cross-check!
            c_gem_t1, l_gem_t1 = dstate.lease_next(
                ip_hash="ip3", package="eth", informalizer_model="google/gemini-4-hydrogen"
            )
            self.assertEqual(c_gem_t1, 200)
            self.assertEqual(l_gem_t1["module"], "ModA")
            dstate.leases.clear()

            # Record 2nd and 3rd verified models on ModA (gemini-4-hydrogen and gpt-6.2-astra)
            for idx, m_id in enumerate(("google/gemini-4-hydrogen", "openai/gpt-6.2-astra"), start=5):
                st.record_attempt({
                    "project_commit": DummyProj.commit, "package": "eth", "module": "ModA", "module_sha256": "a" * 64,
                    "sample": idx, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": m_id, "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                    "account_sha256": f"{idx}" * 64, "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                    "judgment_key": "j" * 32, "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                    "verified": True,
                })
            # ModA now has 3 verified models (capped!), while ModB has 1 verified model (gemini).
            # A 4th model (mistral-large-4) skips ModA (vcount=3 == max) and receives ModB (vcount=1)!
            c_m4, l_m4 = dstate.lease_next(ip_hash="ip4", package="eth", informalizer_model="mistral-large-4")
            self.assertEqual(c_m4, 200)
            self.assertEqual(l_m4["module"], "ModB")
            dstate.leases.clear()

            # Once ModB also reaches 3 verified models, even a brand-new 5th model gets 404!
            for idx, m_id in enumerate(("openai/gpt-6.2-astra", "mistral-large-4"), start=7):
                st.record_attempt({
                    "project_commit": DummyProj.commit, "package": "eth", "module": "ModB", "module_sha256": "b" * 64,
                    "sample": idx, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": m_id, "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                    "account_sha256": f"{idx}" * 64, "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                    "judgment_key": "j" * 32, "outcomes": {"correct": 1, "wrong": 0, "not_decided": 0},
                    "verified": True,
                })
            self.assertEqual(
                dstate.lease_next(ip_hash="ip5", package="eth", informalizer_model="qwen-3-max")[0],
                404,
            )

    def test_desk_model_binding_and_tier1_cap_and_ordering(self):
        from dragoman import desk, store

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            prep = {}
            for m in ("ModA", "ModB"):
                (proj_root / f"{m}.lean").write_text(f"theorem {m}_thm : True := trivial\n", encoding="utf-8")
                in_dir = Path(tmp) / f"in_{m}"
                in_dir.mkdir()
                (in_dir / "declarations.txt").write_text(f"D1. {m}.thm (theorem)\n", encoding="utf-8")
                (in_dir / "context.txt").write_text("", encoding="utf-8")
                (in_dir / "source.txt").write_text("theorem thm : True := trivial\n", encoding="utf-8")
                tpath = Path(tmp) / f"targets_{m}.json"
                tpath.write_text(
                    json.dumps({"targets": [{"name": f"{m}.thm", "kind": "theorem"}]}), encoding="utf-8"
                )
                prep[m] = {
                    "module": m,
                    "path": f"{m}.lean",
                    "sha256": ("a" if m == "ModA" else "b") * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, f"ctx_{m}.lean"),
                }

            class DummyProj:
                name = "eth"
                root = str(proj_root)
                commit = "f" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=os.devnull, work_dir=tmp,
                prepared_map=prep, ordered_modules=["ModA", "ModB"], st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                expected_package="eth", max_attempts_per_module=3, max_verified_models_per_module=3,
                min_account_bytes=30,
            )

            # P1-1: Model bait-and-switch between lease_next ("model-b") and prescreen_and_enqueue ("model-a") -> 401
            c_l, lease_b = dstate.lease_next(ip_hash="ip1", package="eth", informalizer_model="vendor/model-b")
            self.assertEqual(c_l, 200)
            mod_leased = lease_b["module"]
            valid_md = f"# Setting\n\nSection D1 establishes `{mod_leased}.thm` via direct computation.\n"
            c_bait, err_bait = dstate.prescreen_and_enqueue({
                "lease_id": lease_b["lease_id"],
                "ip_hash": "ip1",
                "package": "eth",
                "module": mod_leased,
                "informalizer_model": "model-a",
                "account_markdown": valid_md,
            })
            self.assertEqual(c_bait, 401)
            self.assertIn("informalizer_model", err_bait["error"])
            # Lease was NOT consumed by the 401 mismatch, so submitting with matching normalized model succeeds
            c_ok, sub_ok = dstate.prescreen_and_enqueue({
                "lease_id": lease_b["lease_id"],
                "ip_hash": "ip1",
                "package": "eth",
                "module": mod_leased,
                "informalizer_model": "openrouter/vendor/Model B",
                "account_markdown": valid_md,
            })
            self.assertEqual(c_ok, 202)
            self.assertEqual(sub_ok["status"], "queued")
            dstate.submissions.clear()
            dstate.work_queue.get_nowait()

            # P1-2: Tier-1 least-attempted ordering & unverified cap across models
            # ModA: 1 verified (model-1) + 2 failed (model-2, model-3) -> vcount=1, unverified=2
            # ModB: 1 verified (model-4) + 0 failed -> vcount=1, unverified=0
            def rec(mod, model, verified, idx):
                st.record_attempt({
                    "project_commit": DummyProj.commit, "package": "eth", "module": mod,
                    "module_sha256": ("a" if mod == "ModA" else "b") * 64,
                    "sample": idx, "reformalize_sample": 1, "context_mode": "signatures",
                    "informalizer": model, "reformalizer": "deepseek/deepseek-v4.1-flash-1017",
                    "account_sha256": f"{idx:064d}", "context_sha256": "c" * 64, "rebuild_sha256": "r" * 64,
                    "judgment_key": "j" * 32,
                    "outcomes": {"correct": 1 if verified else 0, "wrong": 0 if verified else 1, "not_decided": 0},
                    "verified": verified,
                })

            rec("ModA", "model-1", True, 1)
            rec("ModA", "model-2", False, 2)
            rec("ModA", "model-3", False, 3)
            rec("ModB", "model-4", True, 4)

            # Least-attempted ordering: model-5 must get ModB (unverified=0) before ModA (unverified=2)
            c_ord, l_ord = dstate.lease_next(ip_hash="ip2", package="eth", informalizer_model="model-5")
            self.assertEqual(c_ord, 200)
            self.assertEqual(l_ord["module"], "ModB")
            dstate.leases.clear()

            # Now ModA receives a 3rd failed attempt (total_attempts=4, len(vset)=1 -> unverified=3 == cap),
            # and ModB receives a 2nd verification (vcount=2, unverified=0).
            rec("ModA", "model-5", False, 5)
            rec("ModB", "model-5", True, 6)

            # model-6 must skip ModA (vcount=1 but unverified == max_attempts_per_module) and get ModB (vcount=2)
            c_skip, l_skip = dstate.lease_next(ip_hash="ip3", package="eth", informalizer_model="model-6")
            self.assertEqual(c_skip, 200)
            self.assertEqual(l_skip["module"], "ModB")

            # While ModB is leased to ip3/model-6, model-7 sees ModB as busy+eligible -> 429,
            # whereas model-5 already verified ModB and failed ModA (and ModA is capped) -> 404.
            self.assertEqual(
                dstate.lease_next(ip_hash="ip4", package="eth", informalizer_model="model-7")[0], 429
            )
            dstate.leases.clear()
            rec("ModB", "model-6", True, 7)  # ModB now at vcount=3 == max_verified_models_per_module
            # ModA is still at vcount=1, unverified=3 (capped!), so brand-new model-7 gets 404!
            self.assertEqual(
                dstate.lease_next(ip_hash="ip4", package="eth", informalizer_model="model-7")[0], 404
            )

    def test_desk_rejects_duplicate_slug_and_shared_paths(self):
        from unittest import mock
        from dragoman import cli, desk, project, store

        with tempfile.TemporaryDirectory() as tmp:
            def make_min_pkg(name):
                base = Path(tmp) / name
                proj_dir = base / "proj"
                proj_dir.mkdir(parents=True)
                (proj_dir / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
                (proj_dir / "lakefile.toml").write_text(
                    f'name = "{name}"\n[[lean_lib]]\nname = "ModA"\nroots = ["ModA"]\n',
                    encoding="utf-8",
                )
                (proj_dir / "ModA.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
                subprocess.run(["git", "init", "-q", str(proj_dir)], check=True)
                subprocess.run(["git", "-C", str(proj_dir), "config", "user.name", "dial481"], check=True)
                subprocess.run(
                    ["git", "-C", str(proj_dir), "config", "user.email", "248182468+dial481@users.noreply.github.com"],
                    check=True,
                )
                subprocess.run(["git", "-C", str(proj_dir), "add", "-A"], check=True)
                subprocess.run(["git", "-C", str(proj_dir), "commit", "-q", "-m", "init"], check=True)

                prep_dir = base / "prep"
                (prep_dir / "targets").mkdir(parents=True)
                (prep_dir / "inputs" / "ModA").mkdir(parents=True)
                (prep_dir / "harness" / "RoundTrip" / "Context").mkdir(parents=True)
                (prep_dir / "targets" / "ModA.json").write_text(
                    json.dumps({"sha256": "a" * 64, "targets": [], "private": []}), encoding="utf-8"
                )
                (prep_dir / "inputs.json").write_text(json.dumps({"ModA": {}}), encoding="utf-8")
                (prep_dir / "harness-files.json").write_text(json.dumps({"ModA": {}}), encoding="utf-8")
                work_dir = base / "work"
                work_dir.mkdir(parents=True)
                store_dir = base / "store"
                return {
                    "proj": project.Project(str(proj_dir)),
                    "proj_dir": str(proj_dir),
                    "prep_dir": str(prep_dir),
                    "work_dir": str(work_dir),
                    "store_dir": str(store_dir),
                    "tc_dir": str(base / "tc"),
                    "tools_dir": str(base / "tools"),
                }

            p1 = make_min_pkg("pkg1")
            p2 = make_min_pkg("pkg2")

            # Duplicate slug in list-form --packages-config
            dup_slug_cfg = Path(tmp) / "dup_slug.json"
            dup_slug_cfg.write_text(json.dumps([
                {"slug": "eth", "project": p1["proj_dir"], "prepared_dir": p1["prep_dir"],
                 "work": p1["work_dir"], "store": p1["store_dir"]},
                {"slug": "eth", "project": p2["proj_dir"], "prepared_dir": p2["prep_dir"],
                 "work": p2["work_dir"], "store": p2["store_dir"]},
            ]), encoding="utf-8")
            with mock.patch("dragoman.cli.ensure_tools", return_value=(p1["tc_dir"], p1["tools_dir"])):
                with self.assertRaises(project.ProjectError):
                    cli._load_extra_packages_config(str(dup_slug_cfg))

            # Shared work realpath via symlink in --packages-config
            work_link = Path(tmp) / "pkg2_work_link"
            work_link.symlink_to(p1["work_dir"])
            shared_work_cfg = Path(tmp) / "shared_work.json"
            shared_work_cfg.write_text(json.dumps({
                "pkg-a": {"project": p1["proj_dir"], "prepared_dir": p1["prep_dir"],
                          "work": p1["work_dir"], "store": p1["store_dir"]},
                "pkg-b": {"project": p2["proj_dir"], "prepared_dir": p2["prep_dir"],
                          "work": str(work_link), "store": p2["store_dir"]},
            }), encoding="utf-8")
            with mock.patch("dragoman.cli.ensure_tools", return_value=(p1["tc_dir"], p1["tools_dir"])):
                with self.assertRaises(project.ProjectError):
                    cli._load_extra_packages_config(str(shared_work_cfg))

            # Shared store realpath in --packages-config
            store_link = Path(tmp) / "pkg2_store_link"
            Path(p1["store_dir"]).mkdir(parents=True, exist_ok=True)
            store_link.symlink_to(p1["store_dir"])
            shared_store_cfg = Path(tmp) / "shared_store.json"
            shared_store_cfg.write_text(json.dumps({
                "pkg-a": {"project": p1["proj_dir"], "prepared_dir": p1["prep_dir"],
                          "work": p1["work_dir"], "store": p1["store_dir"]},
                "pkg-b": {"project": p2["proj_dir"], "prepared_dir": p2["prep_dir"],
                          "work": p2["work_dir"], "store": str(store_link)},
            }), encoding="utf-8")
            with mock.patch("dragoman.cli.ensure_tools", return_value=(p1["tc_dir"], p1["tools_dir"])):
                with self.assertRaises(project.ProjectError):
                    cli._load_extra_packages_config(str(shared_store_cfg))

            # DeskState.__init__ rejects duplicate slug, shared work_dir, or shared store.root against primary
            st1 = store.Store(p1["store_dir"])
            st2 = store.Store(p2["store_dir"])
            st1_alias = store.Store(str(store_link))
            common_kw = dict(
                project=p1["proj"], tc_dir=p1["tc_dir"], tools_dir=p1["tools_dir"],
                landrun=os.devnull, work_dir=p1["work_dir"], prepared_map={},
                ordered_modules=[], st=st1, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                expected_package="primary-pkg",
            )
            with self.assertRaises(project.ProjectError):
                desk.DeskState(**common_kw, extra_packages={
                    "primary-pkg": {"project": p2["proj"], "prepared_map": {}, "ordered_modules": [],
                                    "work_dir": p2["work_dir"], "store": st2}
                })
            with self.assertRaises(project.ProjectError):
                desk.DeskState(**common_kw, extra_packages={
                    "other-pkg": {"project": p2["proj"], "prepared_map": {}, "ordered_modules": [],
                                  "work_dir": str(work_link), "store": st2}
                })
            with self.assertRaises(project.ProjectError):
                desk.DeskState(**common_kw, extra_packages={
                    "other-pkg": {"project": p2["proj"], "prepared_map": {}, "ordered_modules": [],
                                  "work_dir": p2["work_dir"], "store": st1_alias}
                })

    def test_desk_cli_secret_file_and_modules_file(self):
        from unittest import mock
        from dragoman import cli

        parser = cli.build_parser()
        ns = parser.parse_args([
            "desk", "--project", "proj", "--work", "work", "--store", "store",
            "--landrun", "landrun", "--cap", "1.50",
            "--secret-file", "desk.secret", "--modules-file", "mods.txt",
        ])
        self.assertEqual(ns.secret_file, "desk.secret")
        self.assertEqual(ns.modules_file, "mods.txt")

        with tempfile.TemporaryDirectory() as tmp:
            proj_dir = Path(tmp) / "proj"
            proj_dir.mkdir()
            (proj_dir / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
            (proj_dir / "lakefile.toml").write_text(
                'name = "demo"\n[[lean_lib]]\nname = "ModA"\nroots = ["ModA"]\n'
                '[[lean_lib]]\nname = "ModB"\nroots = ["ModB"]\n',
                encoding="utf-8",
            )
            (proj_dir / "ModA.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (proj_dir / "ModB.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(proj_dir)], check=True)
            subprocess.run(["git", "-C", str(proj_dir), "config", "user.name", "dial481"], check=True)
            subprocess.run(
                ["git", "-C", str(proj_dir), "config", "user.email", "248182468+dial481@users.noreply.github.com"],
                check=True,
            )
            subprocess.run(["git", "-C", str(proj_dir), "add", "-A"], check=True)
            subprocess.run(["git", "-C", str(proj_dir), "commit", "-q", "-m", "init"], check=True)

            models_path = Path(tmp) / "models.json"
            models_path.write_text(json.dumps({
                "deepseek/deepseek-v4.1-flash-1017": {
                    "api": "openai-compatible",
                    "endpoint": "http://127.0.0.1:9999/v1/chat/completions",
                    "key_env": "DUMMY_KEY",
                    "max_input_tokens": 8192,
                    "max_output_tokens": 4096,
                    "input_usd_per_million": "0.10",
                    "output_usd_per_million": "0.20",
                }
            }), encoding="utf-8")
            creds_path = Path(tmp) / "creds.json"
            creds_path.write_text(json.dumps({"DUMMY_KEY": "dummy"}), encoding="utf-8")
            sec_path = Path(tmp) / "origin.secret"
            sec_path.write_text("  bearer-secret-from-file \n", encoding="utf-8")
            mods_path = Path(tmp) / "modules.txt"
            mods_path.write_text("# selected modules\nModB\n", encoding="utf-8")

            captured = {}

            class DummySrv:
                def serve_forever(self):
                    return None

            def fake_serve(dstate, host="127.0.0.1", port=8815):
                captured["dstate"] = dstate
                return DummySrv()

            work_dir = Path(tmp) / "work"
            store_dir = Path(tmp) / "store"
            fake_prep = {"ModB": {"module": "ModB", "path": "ModB.lean", "sha256": "b" * 64, "targets_count": 1}}

            with mock.patch("dragoman.cli.ensure_tools", return_value=(str(work_dir / "tc"), str(work_dir / "tools"))), \
                 mock.patch("dragoman.cli.prepare_modules", return_value=fake_prep) as m_prep, \
                 mock.patch("dragoman.desk.serve_desk", side_effect=fake_serve):
                rc = cli.main([
                    "desk", "--project", str(proj_dir), "--work", str(work_dir), "--store", str(store_dir),
                    "--landrun", os.devnull, "--cap", "2.00",
                    "--models-config", str(models_path), "--credentials", str(creds_path),
                    "--secret-file", str(sec_path), "--modules-file", str(mods_path),
                ])
            self.assertEqual(rc, 0)
            self.assertEqual(m_prep.call_args[0][4], ["ModB"])
            self.assertEqual(captured["dstate"].origin_secret, "bearer-secret-from-file")
            self.assertEqual(captured["dstate"].ordered_modules, ["ModB"])

            empty_sec = Path(tmp) / "empty.secret"
            empty_sec.write_text("   \n", encoding="utf-8")
            with mock.patch("dragoman.cli.ensure_tools", return_value=(str(work_dir / "tc"), str(work_dir / "tools"))), \
                 mock.patch("dragoman.cli.prepare_modules", return_value=fake_prep):
                with self.assertRaises(project.ProjectError):
                    cli.main([
                        "desk", "--project", str(proj_dir), "--work", str(work_dir), "--store", str(store_dir),
                        "--landrun", os.devnull, "--cap", "2.00",
                        "--models-config", str(models_path), "--credentials", str(creds_path),
                        "--secret-file", str(empty_sec), "--modules-file", str(mods_path),
                    ])

    def test_desk_http_post_body_ceiling_262144(self):
        import http.server
        import threading
        import urllib.error
        import urllib.request
        from dragoman import desk

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            (proj_root / "ModA.lean").write_text("theorem foo : True := trivial\n", encoding="utf-8")
            in_dir = Path(tmp) / "in_ModA"
            in_dir.mkdir()
            (in_dir / "declarations.txt").write_text("D1. ModA.foo (theorem)\n", encoding="utf-8")
            (in_dir / "context.txt").write_text("", encoding="utf-8")
            (in_dir / "source.txt").write_text("theorem foo : True := trivial\n", encoding="utf-8")
            tpath = Path(tmp) / "targets_ModA.json"
            tpath.write_text(json.dumps({"targets": [{"name": "ModA.foo", "kind": "theorem"}]}), encoding="utf-8")

            class DummyProj:
                name = "riemann-hypothesis"
                root = str(proj_root)
                commit = "4" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            prep = {
                "ModA": {
                    "module": "ModA",
                    "path": "ModA.lean",
                    "sha256": "a" * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, "ctx.lean"),
                }
            }
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=tmp, work_dir=tmp,
                prepared_map=prep, ordered_modules=["ModA"], st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
            )
            code_l, lease = dstate.lease_next(
                ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-opus-5-5"
            )
            self.assertEqual(code_l, 200)

            # Valid <=131072-byte Markdown whose JSON-escaped body exceeds 160000 bytes (e.g. ~180 KiB)
            md_body = "# Setting\n\nSection D1 states `ModA.foo`.\n" + ("\\\\\n" * 30000)
            self.assertLessEqual(len(md_body.encode("utf-8")), 131072)
            payload_bytes = json.dumps({
                "lease_id": lease["lease_id"],
                "ip_hash": "ip1",
                "package": "riemann-hypothesis",
                "module": "ModA",
                "informalizer_model": "claude-opus-5-5",
                "account_markdown": md_body,
            }).encode("utf-8")
            self.assertGreater(len(payload_bytes), 160000)
            self.assertLessEqual(len(payload_bytes), desk.MAX_POST_BODY_BYTES)

            srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), desk.make_handler(dstate))
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                req_ok = urllib.request.Request(
                    f"http://127.0.0.1:{srv.server_address[1]}/internal/submit",
                    data=payload_bytes,
                    headers={"Authorization": "Bearer sec", "Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req_ok, timeout=5) as resp:
                    self.assertEqual(resp.status, 202)

                oversized = b'{"pad":"' + (b"a" * desk.MAX_POST_BODY_BYTES) + b'"}'
                self.assertGreater(len(oversized), desk.MAX_POST_BODY_BYTES)
                req_big = urllib.request.Request(
                    f"http://127.0.0.1:{srv.server_address[1]}/internal/submit",
                    data=oversized,
                    headers={"Authorization": "Bearer sec", "Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as herr:
                    urllib.request.urlopen(req_big, timeout=5)
                self.assertEqual(herr.exception.code, 413)
            finally:
                srv.shutdown()
                srv.server_close()

    def test_desk_global_active_lease_cap_and_ttl(self):
        from dragoman import desk, store

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            prep = {}
            ordered = ["ModA", "ModB", "ModC"]
            for m in ordered:
                (proj_root / f"{m}.lean").write_text(f"theorem {m}_thm : True := trivial\n", encoding="utf-8")
                in_dir = Path(tmp) / f"in_{m}"
                in_dir.mkdir()
                (in_dir / "declarations.txt").write_text(f"D1. {m}.thm (theorem)\n", encoding="utf-8")
                (in_dir / "context.txt").write_text("", encoding="utf-8")
                (in_dir / "source.txt").write_text(f"theorem {m}_thm : True := trivial\n", encoding="utf-8")
                tpath = Path(tmp) / f"targets_{m}.json"
                tpath.write_text(json.dumps({"targets": [{"name": f"{m}.thm", "kind": "theorem"}]}), encoding="utf-8")
                prep[m] = {
                    "module": m,
                    "path": f"{m}.lean",
                    "sha256": "a" * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, f"ctx_{m}.lean"),
                }

            class DummyProj:
                name = "riemann-hypothesis"
                root = str(proj_root)
                commit = "4" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            default_state = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=os.devnull, work_dir=tmp,
                prepared_map=prep, ordered_modules=ordered, st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
            )
            self.assertEqual(default_state.max_global_active_leases, 32)
            self.assertEqual(default_state.lease_ttl_seconds, 1800)

            capped = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=os.devnull, work_dir=tmp,
                prepared_map=prep, ordered_modules=ordered, st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                max_active_per_ip=4, max_global_active_leases=2,
            )
            c1, l1 = capped.lease_next(ip_hash="ip1", package="riemann-hypothesis", informalizer_model="model-a")
            c2, l2 = capped.lease_next(ip_hash="ip2", package="riemann-hypothesis", informalizer_model="model-a")
            self.assertEqual((c1, c2), (200, 200))
            self.assertNotEqual(l1["module"], l2["module"])

            # Distinct third IP hits global active lease cap -> 429 even though per-IP count is 0 and ModC is free
            c3, err3 = capped.lease_next(ip_hash="ip3", package="riemann-hypothesis", informalizer_model="model-a")
            self.assertEqual(c3, 429)
            self.assertIn("global active lease capacity", err3["error"])

            # Expiring one lease frees capacity on the next lease_next prune
            capped.leases[l1["lease_id"]]["expires_at"] = 0.0
            c4, l4 = capped.lease_next(ip_hash="ip3", package="riemann-hypothesis", informalizer_model="model-a")
            self.assertEqual(c4, 200)
            self.assertEqual(l4["module"], l1["module"])

    def test_desk_source_overlap_ratio_blocks_interleaved_copy_and_admits_prose(self):
        from dragoman import desk, store

        src_lines = [
            "theorem sum_comm_assoc (a b c d e f g h : Nat) :",
            "    a + b + c + d + e + f + g + h = h + g + f + e + d + c + b + a := by",
            "  have h1 : a + b + c + d = d + c + b + a := by omega",
            "  have h2 : e + f + g + h = h + g + f + e := by omega",
            "  omega",
        ]
        orig_src = "\n".join(src_lines) + "\n"
        self.assertGreaterEqual(len(metrics.lean_tokens(orig_src)), 20)

        # Interleaved copy attack: insert a marker token every 8 source tokens so longest_copied_run <= 12
        src_toks = metrics.lean_tokens(orig_src)
        interleaved_chunks = []
        for idx in range(0, len(src_toks), 8):
            interleaved_chunks.append(" ".join(src_toks[idx:idx + 8]))
        attack_md = (
            "# Setting\n\nSection D1 proves `ModA.sum_comm_assoc` as follows: "
            + " note ".join(interleaved_chunks)
            + "\n"
        )
        gate_attack = metrics.account_gate(attack_md, orig_src, pipeline.COPY_LIMIT)
        self.assertTrue(gate_attack["admissible"])
        self.assertLessEqual(gate_attack["longest_copied_run"], pipeline.COPY_LIMIT)
        self.assertGreater(desk._source_overlap_ratio(attack_md, orig_src), 0.35)

        honest_md = (
            "# Setting\n\n"
            "We consider eight natural numbers $a, b, c, d, e, f, g, h \\in \\mathbb{N}$ "
            "and establish the complete reversal identity for their iterated sum in `ModA.sum_comm_assoc`. "
            "First, by repeated application of associativity and commutativity of addition on $\\mathbb{N}$, "
            "the prefix sum of the first four summands equals its reversal. "
            "Second, the exact same reasoning applies to the suffix sum of the remaining four summands. "
            "Combining these two intermediate equalities and commuting the outer pair of four-term blocks "
            "yields the full eight-term reversal identity.\n"
        )
        self.assertGreaterEqual(len(metrics.account_tokens(honest_md)), 40)
        self.assertTrue(metrics.account_gate(honest_md, orig_src, pipeline.COPY_LIMIT)["admissible"])
        self.assertLess(desk._source_overlap_ratio(honest_md, orig_src), 0.10)

        with tempfile.TemporaryDirectory() as tmp:
            proj_root = Path(tmp) / "proj"
            proj_root.mkdir()
            (proj_root / "ModA.lean").write_text(orig_src, encoding="utf-8")
            in_dir = Path(tmp) / "in_ModA"
            in_dir.mkdir()
            (in_dir / "declarations.txt").write_text("D1. ModA.sum_comm_assoc (theorem)\n", encoding="utf-8")
            (in_dir / "context.txt").write_text("", encoding="utf-8")
            (in_dir / "source.txt").write_text(orig_src, encoding="utf-8")
            tpath = Path(tmp) / "targets_ModA.json"
            tpath.write_text(
                json.dumps({"targets": [{"name": "ModA.sum_comm_assoc", "kind": "theorem"}]}),
                encoding="utf-8",
            )

            class DummyProj:
                name = "riemann-hypothesis"
                root = str(proj_root)
                commit = "4" * 40
                lean_version = "v4.33.1"
                mathlib_rev = "0df444a360ea"

            st = store.Store(os.path.join(tmp, "store"))
            prep = {
                "ModA": {
                    "module": "ModA",
                    "path": "ModA.lean",
                    "sha256": "a" * 64,
                    "targets_count": 1,
                    "targets_path": str(tpath),
                    "inputs_dir": str(in_dir),
                    "harness_build_dir": os.path.join(tmp, "hb"),
                    "context_lean_path": os.path.join(tmp, "ctx.lean"),
                }
            }
            dstate = desk.DeskState(
                project=DummyProj(), tc_dir=tmp, tools_dir=tmp, landrun=os.devnull, work_dir=tmp,
                prepared_map=prep, ordered_modules=["ModA"], st=st, client_obj=None,
                reformalizer="deepseek/deepseek-v4.1-flash-1017", origin_secret="sec",
                min_account_bytes=40,
            )
            c_l, lease = dstate.lease_next(
                ip_hash="ip1", package="riemann-hypothesis", informalizer_model="claude-sonnet-5-5"
            )
            self.assertEqual(c_l, 200)

            c_att, err_att = dstate.prescreen_and_enqueue({
                "lease_id": lease["lease_id"],
                "ip_hash": "ip1",
                "package": "riemann-hypothesis",
                "module": "ModA",
                "informalizer_model": "claude-sonnet-5-5",
                "account_markdown": attack_md,
            })
            self.assertEqual(c_att, 400)
            self.assertIn("n-gram overlap", err_att["error"])

            # Lease was not consumed by 400 rejection, so honest English+LaTeX prose succeeds
            c_ok, sub_ok = dstate.prescreen_and_enqueue({
                "lease_id": lease["lease_id"],
                "ip_hash": "ip1",
                "package": "riemann-hypothesis",
                "module": "ModA",
                "informalizer_model": "claude-sonnet-5-5",
                "account_markdown": honest_md,
            })
            self.assertEqual(c_ok, 202)
            self.assertEqual(sub_ok["status"], "queued")


if __name__ == "__main__":
    unittest.main()
