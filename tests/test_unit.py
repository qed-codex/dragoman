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


if __name__ == "__main__":
    unittest.main()
