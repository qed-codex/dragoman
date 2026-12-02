"""Loopback HTTP verification worker (`dragoman desk`) backing `/desk/next` and `/desk/submit`."""

import hmac
import http.server
import json
import os
import queue
import re
import threading
import time
import uuid
from collections import OrderedDict
from decimal import Decimal
from pathlib import Path

from . import client, grade, inputs, metrics, pipeline, prompts, store

MAX_TRACKED_ENTRIES = 10000
FENCE_RE = re.compile(r"^[ \t]{0,3}(?:```|~~~)", re.M)


def load_prepared_dir(project, prep_root, work_dir, modules=None):
    """Load pre-extracted module targets, context packs, and harness metadata from disk."""
    prep_root = os.path.abspath(prep_root)
    work_dir = os.path.abspath(work_dir)
    with open(os.path.join(prep_root, "inputs.json"), encoding="utf-8") as f:
        inputs_json = json.load(f)
    with open(os.path.join(prep_root, "harness-files.json"), encoding="utf-8") as f:
        harness_json = json.load(f)
    harness_root = os.path.join(prep_root, "harness")
    harness_build = os.path.join(work_dir, "harness-build")
    os.makedirs(harness_build, exist_ok=True)
    selected = list(modules) if modules is not None else sorted(inputs_json)
    prepared = {}
    for m in selected:
        if m not in inputs_json or m not in project.modules:
            continue
        rel_id = m.replace(".", os.sep)
        tjson_path = os.path.join(prep_root, "targets", rel_id + ".json")
        with open(tjson_path, encoding="utf-8") as f:
            tjson = json.load(f)
        ctx_path = os.path.join(harness_root, "RoundTrip", "Context", rel_id + ".lean")
        with open(os.path.join(project.root, project.modules[m]), encoding="utf-8") as f:
            src = f.read()
        _, header_imports = inputs.parse_header(src)
        project_imports = [imp for imp in header_imports if imp in project.modules]
        prepared[m] = {
            "item": m,
            "module": m,
            "path": project.modules[m],
            "sha256": tjson["sha256"],
            "anchor": tjson.get("anchor"),
            "targets_path": tjson_path,
            "inputs_dir": os.path.join(prep_root, "inputs", rel_id),
            "context_lean_path": ctx_path,
            "challenge_lean_path": None,
            "harness_root": harness_root,
            "harness_build_dir": harness_build,
            "project_imports": project_imports,
            "targets_count": len(tjson["targets"]),
            "private_count": len(tjson["private"]),
            "inputs_summary": inputs_json[m],
            "harness_summary": harness_json[m],
        }
    return prepared


def _req_str(payload, key, *, max_len=256):
    val = payload.get(key)
    if not isinstance(val, str) or not val or len(val) > max_len:
        return None
    return val


def _opt_str(payload, key, *, max_len=256):
    val = payload.get(key, "")
    if val is None:
        return ""
    if not isinstance(val, str) or len(val) > max_len:
        return None
    return val


class DeskState:
    def __init__(self, *, project, tc_dir, tools_dir, landrun, work_dir, prepared_map,
                 ordered_modules, st, client_obj, reformalizer, origin_secret,
                 comparator_dir=None, expected_package=None, max_active_per_ip=4,
                 max_attempts_per_module=3, strike_limit=3, cooldown_seconds=86400,
                 lease_ttl_seconds=3600, max_queue=32, min_account_bytes=500,
                 max_account_bytes=131072):
        self.project = project
        self.tc_dir = tc_dir
        self.tools_dir = tools_dir
        self.landrun = landrun
        self.work_dir = work_dir
        self.prepared_map = prepared_map
        self.ordered_modules = list(ordered_modules)
        self.store = st
        self.client = client_obj
        self.reformalizer = reformalizer
        self.origin_secret = origin_secret
        self.comparator_dir = comparator_dir
        self.expected_package = expected_package or getattr(project, "name", None)
        self.max_active_per_ip = max_active_per_ip
        self.max_attempts_per_module = max_attempts_per_module
        self.strike_limit = strike_limit
        self.cooldown_seconds = cooldown_seconds
        self.lease_ttl_seconds = lease_ttl_seconds
        self.min_account_bytes = min_account_bytes
        self.max_account_bytes = max_account_bytes

        self.lock = threading.Lock()
        self.leases = {}                      # lease_id -> dict
        self.consumed_leases = OrderedDict()  # lease_id -> float
        self.seen_accounts = OrderedDict()    # sha256 -> float
        self.strikes = {}                     # ip_hash -> {"count": int, "until": float}
        self.submissions = OrderedDict()      # submission_id -> dict
        self.work_queue = queue.Queue(maxsize=max_queue)

        self.tmpls = prompts.load_templates()
        self.grev = grade.grader_version()
        self.gsettings = store.default_grader_settings(comparator_enabled=bool(comparator_dir))

    def _worst_call_usd(self):
        if self.client is None:
            return Decimal("0")
        cfg = self.client.models.get(self.reformalizer)
        if not cfg:
            return Decimal("0")
        max_in = Decimal(int(cfg["max_input_tokens"]))
        max_out = Decimal(int(cfg["max_output_tokens"]))
        return (
            max_in * client.money(cfg["input_usd_per_million"])
            + max_out * client.money(cfg["output_usd_per_million"])
        ) / client.MILLION

    def _has_budget_headroom_locked(self, extra_jobs=1):
        if self.client is None:
            return True
        spent, reserved = self.client.totals()
        if spent + reserved >= self.client.cap:
            return False
        queued_jobs = sum(1 for s in self.submissions.values() if s.get("status") == "queued")
        worst = self._worst_call_usd()
        return (spent + reserved + Decimal(queued_jobs + extra_jobs) * worst) <= self.client.cap

    def _prune_locked(self, now):
        expired = [lid for lid, rec in self.leases.items() if rec["expires_at"] <= now]
        for lid in expired:
            del self.leases[lid]
        expired_strikes = [
            ip for ip, s in self.strikes.items()
            if s.get("until", 0) > 0 and s["until"] <= now
        ]
        for ip in expired_strikes:
            del self.strikes[ip]
        while len(self.consumed_leases) > MAX_TRACKED_ENTRIES:
            self.consumed_leases.popitem(last=False)
        while len(self.seen_accounts) > MAX_TRACKED_ENTRIES:
            self.seen_accounts.popitem(last=False)
        while len(self.submissions) > MAX_TRACKED_ENTRIES:
            oldest_sid, oldest_rec = next(iter(self.submissions.items()))
            if oldest_rec.get("status") in ("queued", "running"):
                break
            self.submissions.pop(oldest_sid, None)

    def _is_cooled_down_locked(self, ip_hash, now):
        st_rec = self.strikes.get(ip_hash)
        return bool(st_rec and st_rec.get("until", 0) > now)

    def check_ip_allowed_locked(self, ip_hash, now):
        if self._is_cooled_down_locked(ip_hash, now):
            return False, "IP is temporarily cooled down after repeated unverified submissions."
        active_leases = sum(1 for r in self.leases.values() if r["ip_hash"] == ip_hash)
        in_flight_jobs = sum(
            1 for s in self.submissions.values()
            if s.get("ip_hash") == ip_hash and s.get("status") in ("queued", "running")
        )
        if active_leases + in_flight_jobs >= self.max_active_per_ip:
            return False, f"Active lease/verification limit ({self.max_active_per_ip}) reached for this IP."
        return True, None

    def record_verification_outcome(self, ip_hash, correct_count, total_count, *, verified=False):
        with self.lock:
            if total_count > 0 and correct_count == 0:
                cur = self.strikes.setdefault(ip_hash, {"count": 0, "until": 0.0})
                cur["count"] += 1
                if cur["count"] >= self.strike_limit:
                    cur["until"] = time.time() + self.cooldown_seconds
            elif verified and ip_hash in self.strikes:
                self.strikes[ip_hash]["count"] = 0

    def lease_next(self, *, ip_hash, package, informalizer_model, contributor="", agent_harness=""):
        if not isinstance(ip_hash, str) or not ip_hash:
            return 400, {"error": "Invalid ip_hash."}
        if not isinstance(package, str) or not package:
            return 400, {"error": "Invalid package."}
        if self.expected_package and package != self.expected_package:
            return 404, {"error": f"Package {package!r} is not served by this desk worker."}
        if not isinstance(informalizer_model, str) or not informalizer_model:
            return 400, {"error": "Invalid informalizer_model."}
        if not isinstance(contributor, str) or not isinstance(agent_harness, str):
            return 400, {"error": "Invalid contributor or agent_harness."}

        now = time.time()
        with self.lock:
            self._prune_locked(now)
            ok, reason = self.check_ip_allowed_locked(ip_hash, now)
            if not ok:
                return 429, {"error": reason}
            if not self._has_budget_headroom_locked(extra_jobs=1):
                return 503, {"error": "Daily desk verification budget cap has been reached."}

            leased_mods = {r["module"] for r in self.leases.values()}
            in_flight_mods = {
                s["module"] for s in self.submissions.values()
                if s.get("status") in ("queued", "running")
            }
            busy_mods = leased_mods | in_flight_mods

            attempt_counts = {}
            retired_mods = set()
            for a in self.store.all_attempts():
                if a.get("project_commit") != self.project.commit:
                    continue
                mod_name = a.get("module")
                if not mod_name:
                    continue
                attempt_counts[mod_name] = attempt_counts.get(mod_name, 0) + 1
                outc = a.get("outcomes") or {}
                tcount = (self.prepared_map.get(mod_name) or {}).get("targets_count", 0)
                if a.get("verified") or (tcount > 0 and outc.get("correct", 0) == tcount):
                    retired_mods.add(mod_name)

            # Never lease the same module concurrently, retire verified/statement-complete modules,
            # walk least-attempted modules first (0 -> 1 -> ...), and cap total attempts per module.
            chosen = None
            for target_tries in range(self.max_attempts_per_module):
                for m in self.ordered_modules:
                    if m in retired_mods or m in busy_mods or self.prepared_map[m]["targets_count"] == 0:
                        continue
                    if attempt_counts.get(m, 0) == target_tries:
                        chosen = m
                        break
                if chosen:
                    break
            if not chosen:
                any_busy = any(
                    m not in retired_mods
                    and self.prepared_map[m]["targets_count"] > 0
                    and attempt_counts.get(m, 0) < self.max_attempts_per_module
                    for m in self.ordered_modules
                )
                if any_busy:
                    return 429, {"error": "All remaining unverified modules are currently leased; try again shortly."}
                return 404, {"error": "All prepared modules have been verified or reached their attempt limit."}

            prep = self.prepared_map[chosen]
            in_dir = prep["inputs_dir"]
            with open(prep["targets_path"], encoding="utf-8") as f:
                tjson = json.load(f)
            decl_names = [t["name"] for t in tjson["targets"]]
            with open(os.path.join(in_dir, "declarations.txt"), encoding="utf-8") as f:
                decl_txt = f.read()
            with open(os.path.join(in_dir, "context.txt"), encoding="utf-8") as f:
                ctx_txt = f.read()
            with open(os.path.join(in_dir, "source.txt"), encoding="utf-8") as f:
                src_txt = f.read()
            lease_id = str(uuid.uuid4())
            self.leases[lease_id] = {
                "lease_id": lease_id,
                "ip_hash": ip_hash,
                "package": package,
                "module": chosen,
                "issued_at": now,
                "expires_at": now + self.lease_ttl_seconds,
            }
            return 200, {
                "lease_id": lease_id,
                "package": package,
                "module": chosen,
                "module_path": prep["path"],
                "source_commit": self.project.commit,
                "lean_version": self.project.lean_version,
                "mathlib_commit": (self.project.mathlib_rev or "none")[:12],
                "declarations": decl_names,
                "declarations_txt": decl_txt,
                "context_txt": ctx_txt,
                "source_txt": src_txt,
            }

    def prescreen_and_enqueue(self, payload):
        if not isinstance(payload, dict):
            return 400, {"error": "Expected a JSON object."}
        lease_id = _req_str(payload, "lease_id", max_len=128)
        ip_hash = _req_str(payload, "ip_hash", max_len=128)
        mod = _req_str(payload, "module", max_len=512)
        inf_model = _req_str(payload, "informalizer_model", max_len=128)
        contributor = _opt_str(payload, "contributor", max_len=64)
        agent_harness = _opt_str(payload, "agent_harness", max_len=128)
        markdown = payload.get("account_markdown")
        if (lease_id is None or ip_hash is None or mod is None or inf_model is None
                or contributor is None or agent_harness is None or not isinstance(markdown, str)):
            return 400, {"error": "Invalid or missing submission fields."}

        if "\r" in markdown:
            markdown = markdown.replace("\r\n", "\n").replace("\r", "\n")
        md_bytes = markdown.encode("utf-8")
        if len(md_bytes) < self.min_account_bytes:
            return 400, {"error": f"Account is too short ({len(md_bytes)} bytes; minimum {self.min_account_bytes} bytes)."}
        if len(md_bytes) > self.max_account_bytes:
            return 413, {"error": f"Account exceeds {self.max_account_bytes} UTF-8 bytes."}

        first_non_empty = next((ln.strip() for ln in markdown.split("\n") if ln.strip()), "")
        if not re.fullmatch(r"#\s+Setting", first_non_empty):
            return 400, {"error": "Account must begin with a '# Setting' heading."}
        if FENCE_RE.search(markdown):
            return 400, {"error": "Fenced code blocks are not permitted in prose accounts."}

        now = time.time()
        with self.lock:
            self._prune_locked(now)
            if lease_id in self.consumed_leases:
                return 409, {"error": "Lease token has already been used."}
            lease = self.leases.get(lease_id)
            if not lease or lease["ip_hash"] != ip_hash or lease["module"] != mod:
                return 401, {"error": "Unknown or expired lease."}
            if self._is_cooled_down_locked(ip_hash, now):
                return 429, {"error": "IP is cooled down after repeated unverified submissions."}

        prep = self.prepared_map.get(mod)
        if not prep:
            return 400, {"error": "Unknown module."}

        # Synchronous $0 check that every target declaration D1..Dn is named in backticks
        with open(prep["targets_path"], encoding="utf-8") as f:
            tjson = json.load(f)
        for target in tjson.get("targets", []):
            dname = target["name"]
            if f"`{dname}`" not in markdown:
                return 400, {"error": f"Account is missing backticked target declaration `{dname}`."}

        # Synchronous < 5 ms $0 anti-copy & fence gate against full original Lean source
        with open(os.path.join(self.project.root, prep["path"]), encoding="utf-8") as f:
            orig_src = f.read()
        gate_res = metrics.account_gate(markdown, orig_src, pipeline.COPY_LIMIT)
        if not gate_res["admissible"]:
            return 400, {"error": f"Account rejected by anti-copy gate: {gate_res['reason']}"}

        acc_sha = grade.sha256_bytes(md_bytes)
        with self.lock:
            now2 = time.time()
            self._prune_locked(now2)
            if lease_id in self.consumed_leases:
                return 409, {"error": "Lease token has already been used."}
            lease = self.leases.get(lease_id)
            if not lease or lease["ip_hash"] != ip_hash or lease["module"] != mod:
                return 401, {"error": "Unknown or expired lease."}
            if self._is_cooled_down_locked(ip_hash, now2):
                return 429, {"error": "IP is cooled down after repeated unverified submissions."}
            if acc_sha in self.seen_accounts:
                return 409, {"error": "Identical account text has already been submitted."}
            if not self._has_budget_headroom_locked(extra_jobs=1):
                return 503, {"error": "Daily desk verification budget cap has been reached."}

            submission_id = str(uuid.uuid4())
            job = {
                "submission_id": submission_id,
                "ip_hash": ip_hash,
                "module": mod,
                "informalizer_model": inf_model,
                "contributor": contributor or "community",
                "agent_harness": agent_harness,
                "account_markdown": markdown,
                "account_sha256": acc_sha,
                "gate": gate_res,
            }
            try:
                self.work_queue.put_nowait(job)
            except queue.Full:
                return 503, {"error": "Verification queue is full; try again shortly."}

            self.consumed_leases[lease_id] = now2
            self.leases.pop(lease_id, None)
            self.seen_accounts[acc_sha] = now2
            self.submissions[submission_id] = {
                "status": "queued",
                "module": mod,
                "ip_hash": ip_hash,
            }
            depth = self.work_queue.qsize()

        return 202, {
            "submission_id": submission_id,
            "status": "queued",
            "module": mod,
            "queue_depth": depth,
        }

    def status_for(self, sid):
        if not isinstance(sid, str) or not sid:
            return 400, {"error": "Invalid submission_id."}
        with self.lock:
            rec = self.submissions.get(sid)
            qdepth = self.work_queue.qsize()
            if not rec:
                return 404, {"error": "Unknown submission_id."}
            public_rec = {k: v for k, v in rec.items() if k != "ip_hash"}
        return 200, {**public_rec, "submission_id": sid, "queue_depth": qdepth}

    def process_one_job(self, job):
        sid = job["submission_id"]
        mod = job["module"]
        ip_hash = job["ip_hash"]
        with self.lock:
            if self._is_cooled_down_locked(ip_hash, time.time()):
                self.submissions[sid] = {
                    "status": "failed",
                    "module": mod,
                    "ip_hash": ip_hash,
                    "error": "Submission cancelled because client IP entered cooldown.",
                }
                return
            if sid in self.submissions:
                self.submissions[sid]["status"] = "running"

        prep = self.prepared_map[mod]
        msha = prep["sha256"]
        in_dir = prep["inputs_dir"]
        with open(os.path.join(in_dir, "context.txt"), encoding="utf-8") as f:
            ctx_txt = f.read()

        asha = self.store.put_blob(job["account_markdown"])
        csha = self.store.put_blob(ctx_txt)
        mod_slug = mod.replace(".", "_")

        try:
            rel_id = mod.replace(".", os.sep)
            ctx_olean = os.path.join(
                prep["harness_build_dir"], "lib", "lean", "RoundTrip", "Context", rel_id + ".olean"
            )
            if not os.path.exists(ctx_olean):
                hroot = prep.get("harness_root") or prep["context_lean_path"].split(os.sep + "RoundTrip" + os.sep)[0]
                res = inputs.compile_harness_lean(
                    self.project, self.tc_dir, prep["harness_build_dir"],
                    hroot,
                    f"RoundTrip.Context.{mod}", prep["context_lean_path"], mod,
                    landrun=self.landrun, work_dir=self.work_dir,
                )
                if res["exit_code"] != 0:
                    raise RuntimeError("context harness build failed")

            if self.comparator_dir and prep.get("anchor"):
                with open(prep["targets_path"], encoding="utf-8") as f:
                    tjson = json.load(f)
                anchor_obj = next((t for t in tjson.get("targets", []) if t.get("name") == prep["anchor"]), None)
                if anchor_obj and anchor_obj.get("kind") == "theorem":
                    chal_olean = os.path.join(
                        prep["harness_build_dir"], "lib", "lean", "RoundTrip", "Challenge", rel_id + ".olean"
                    )
                    if not os.path.exists(chal_olean):
                        chal_root = os.path.join(self.work_dir, "harness-src")
                        chal_path = os.path.join(chal_root, "RoundTrip", "Challenge", rel_id + ".lean")
                        os.makedirs(os.path.dirname(chal_path), exist_ok=True)
                        with open(os.path.join(self.project.root, prep["path"]), encoding="utf-8") as f:
                            orig_src = f.read()
                        all_decls = tjson.get("targets", []) + tjson.get("private", [])
                        with open(chal_path, "w", encoding="utf-8") as f:
                            f.write(inputs.challenge_text(orig_src, all_decls))
                        cres = inputs.compile_harness_lean(
                            self.project, self.tc_dir, prep["harness_build_dir"],
                            chal_root,
                            f"RoundTrip.Challenge.{mod}", chal_path, mod,
                            landrun=self.landrun, work_dir=self.work_dir,
                        )
                        if cres["exit_code"] != 0:
                            raise RuntimeError("challenge harness build failed")
                    else:
                        chal_path = os.path.join(self.work_dir, "harness-src", "RoundTrip", "Challenge", rel_id + ".lean")
                    prep["challenge_lean_path"] = chal_path

            ref_prompt = self.tmpls["reformalize"].format(
                LEAN_VERSION=self.project.lean_version,
                MATHLIB_REV=(self.project.mathlib_rev or "none")[:12],
                ITEM_ID=mod,
                CONTEXT=ctx_txt,
                ACCOUNT=job["account_markdown"],
            )
            call_path = Path(self.store.root) / "calls" / f"desk.{sid}.{mod_slug}.reformalize.json"
            call_path.parent.mkdir(parents=True, exist_ok=True)
            ref_res = self.client.call(self.reformalizer, [{"role": "user", "content": ref_prompt}], call_path)
            raw_resp = ref_res["content"].encode("utf-8")
            code_str, _ = grade.extract_lean(ref_res["content"], False)
            rsha = self.store.put_blob((code_str or "").encode("utf-8"))
            raw_sha = self.store.put_blob(raw_resp)

            mod_work = os.path.join(self.work_dir, "desk-workers", sid)
            out_dir = os.path.join(mod_work, "grade")
            recs, _ = grade.grade_candidates(
                self.project, self.tc_dir, self.tools_dir, self.landrun, mod_work, prep,
                [("desk", raw_resp, False)], out_dir, comparator_dir=self.comparator_dir,
            )
            grec = recs["desk"]
            decls = store.declaration_records_from_grade(grec, rsha)
            jk = store.judgment_key(self.project.commit, msha, rsha, self.grev, self.gsettings)
            jrec = self.store.put_judgment(jk, {
                "project_commit": self.project.commit,
                "module": mod,
                "module_sha256": msha,
                "rebuild_sha256": rsha,
                "raw_response_sha256": raw_sha,
                "grader_revision": self.grev,
                "grader_settings": self.gsettings,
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
            })
            self.store.record_attempt({
                "project_commit": self.project.commit,
                "module": mod,
                "module_sha256": msha,
                "sample": 1,
                "reformalize_sample": 1,
                "context_mode": "signatures",
                "imported_account_hashes": {},
                "informalizer": job["informalizer_model"],
                "contributor": job["contributor"],
                "agent_harness": job["agent_harness"],
                "reformalizer": self.reformalizer,
                "reformalizer_reported_id": ref_res.get("served_model"),
                "account_sha256": asha,
                "context_sha256": csha,
                "rebuild_sha256": rsha,
                "gate": job["gate"],
                "judgment_key": jk,
                "outcomes": jrec["outcomes"],
                "verified": jrec["verified"],
            })
            outc = jrec["outcomes"]
            self.record_verification_outcome(
                ip_hash, outc.get("correct", 0), prep["targets_count"], verified=bool(jrec["verified"])
            )
            with self.lock:
                self.submissions[sid] = {
                    "status": "complete",
                    "module": mod,
                    "ip_hash": ip_hash,
                    "verified": jrec["verified"],
                    "outcomes": outc,
                    "rebuild_sha256": rsha,
                }
        except ValueError as exc:
            msg = "Daily desk verification budget cap has been reached." if "cap" in str(exc).lower() else "Invalid verification request."
            with self.lock:
                self.submissions[sid] = {"status": "failed", "module": mod, "ip_hash": ip_hash, "error": msg}
        except Exception:
            with self.lock:
                self.submissions[sid] = {
                    "status": "failed",
                    "module": mod,
                    "ip_hash": ip_hash,
                    "error": "Verification worker encountered an internal error.",
                }


def make_handler(desk_state: DeskState):
    class DeskHandler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            return

        def _send_json(self, status, obj):
            raw = json.dumps(obj, sort_keys=True).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def do_POST(self):
            auth = self.headers.get("Authorization", "")
            expected = "Bearer " + desk_state.origin_secret
            if not hmac.compare_digest(auth.encode("utf-8"), expected.encode("utf-8")):
                self._send_json(401, {"error": "Unauthorized origin request."})
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                self._send_json(400, {"error": "Invalid Content-Length."})
                return
            if length <= 0 or length > 160000:
                self._send_json(413, {"error": "Payload size out of bounds."})
                return
            try:
                payload = json.loads(self.rfile.read(length).decode("utf-8"))
            except Exception:
                self._send_json(400, {"error": "Invalid JSON body."})
                return
            if not isinstance(payload, dict):
                self._send_json(400, {"error": "Expected a JSON object."})
                return

            if self.path == "/internal/lease":
                status, resp = desk_state.lease_next(
                    ip_hash=payload.get("ip_hash"),
                    package=payload.get("package", "riemann-hypothesis"),
                    informalizer_model=payload.get("informalizer_model"),
                    contributor=payload.get("contributor", "") if payload.get("contributor") is not None else "",
                    agent_harness=payload.get("agent_harness", "") if payload.get("agent_harness") is not None else "",
                )
                self._send_json(status, resp)
            elif self.path == "/internal/submit":
                status, resp = desk_state.prescreen_and_enqueue(payload)
                self._send_json(status, resp)
            elif self.path == "/internal/status":
                status, resp = desk_state.status_for(payload.get("submission_id"))
                self._send_json(status, resp)
            else:
                self._send_json(404, {"error": "Not found."})

    return DeskHandler


def serve_desk(desk_state: DeskState, host="127.0.0.1", port=8815):
    if host not in ("127.0.0.1", "localhost"):
        raise ValueError("dragoman desk must bind strictly to IPv4 loopback (127.0.0.1 / localhost)")

    def worker_loop():
        while True:
            job = desk_state.work_queue.get()
            if job is None:
                break
            try:
                desk_state.process_one_job(job)
            finally:
                desk_state.work_queue.task_done()

    worker = threading.Thread(target=worker_loop, daemon=True)
    worker.start()
    server = http.server.ThreadingHTTPServer((host, port), make_handler(desk_state))
    return server
