"""Content-addressed SHA-256 store, judgment keying, offline regrading, chained invalidation, and QED Codex export."""

import hashlib
import json
import os
import re
import tempfile
import unicodedata
from contextlib import contextmanager

from .grade import DEFEQ_HEARTBEATS, EQUIV_ATTEMPTS, EQUIV_TIMEOUT, grade_candidates, grader_version, sha256_bytes
from .inputs import prepare_modules
from .project import topo_order


def canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def default_grader_settings(*, heartbeats=200000, defeq_heartbeats=DEFEQ_HEARTBEATS,
                            equiv_attempts=EQUIV_ATTEMPTS, equiv_timeout=EQUIV_TIMEOUT,
                            comparator_enabled=False):
    return {
        "comparator_enabled": bool(comparator_enabled),
        "defeq_heartbeats": int(defeq_heartbeats),
        "equiv_attempts": int(equiv_attempts),
        "equiv_timeout": int(equiv_timeout),
        "heartbeats": int(heartbeats),
    }


def account_key(project_commit, module_sha256, prompt_ver, informalizer, sample, *,
                context_mode="signatures", imported_account_hashes=None):
    payload = {
        "context_mode": context_mode,
        "imported_account_hashes": dict(sorted((imported_account_hashes or {}).items())),
        "informalizer": informalizer,
        "module_sha256": module_sha256,
        "project_commit": project_commit,
        "prompt_version": prompt_ver,
        "sample": int(sample),
    }
    return hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()[:32]


def judgment_key(project_commit, module_sha256, rebuild_sha256, grader_rev, grader_settings):
    """Key the grader's judgment by (project_commit, module_sha256, rebuild_sha256, grader_revision, grader_settings)."""
    payload = {
        "grader_revision": grader_rev,
        "grader_settings": grader_settings,
        "module_sha256": module_sha256,
        "project_commit": project_commit,
        "rebuild_sha256": rebuild_sha256,
    }
    return hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()[:32]


def _model_slug(informalizer):
    if not isinstance(informalizer, str):
        return "unknown"
    s = unicodedata.normalize("NFKC", informalizer).strip().lower()
    s = re.sub(r"/+", "/", s).strip("/")
    if "/" in s:
        s = s.rsplit("/", 1)[-1]
    return re.sub(r"[^a-z0-9]+", "-", s).strip("-") or "unknown"


def _atomic_write_json(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=os.path.dirname(path), mode="w", encoding="utf-8", delete=False) as f:
        tmp = f.name
        json.dump(obj, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.chmod(tmp, 0o644)
    os.replace(tmp, path)


def declaration_records_from_grade(grade_rec, rebuild_sha256):
    """Preserve both statement_pass and kernel_pass alongside outcome and rebuild_sha256 per declaration."""
    out = []
    for t in grade_rec.get("targets", []):
        out.append({
            "name": t["name"],
            "kind": t.get("kind"),
            "outcome": t.get("outcome"),
            "statement_pass": bool(t.get("statement_pass")),
            "kernel_pass": bool(t.get("kernel_pass")),
            "full_pass": bool(t.get("full_pass")),
            "status": t.get("status"),
            "elaboration_status": t.get("elaboration_status"),
            "axioms": list(t.get("axioms", [])),
            "note": t.get("note"),
            "kernel_note": t.get("kernel_note"),
            "rebuild_sha256": rebuild_sha256,
        })
    return out


def is_judgment_verified(jrec):
    """Whether a single judgment record verifies the module (no unioning across attempts)."""
    if not jrec.get("admitted") or jrec.get("failure_code") is not None:
        return False
    if jrec.get("kernel_rejected"):
        return False
    comp = jrec.get("comparator_strict")
    if comp is not None and comp.get("result") != "pass":
        return False
    decls = jrec.get("declarations", [])
    return all(
        d.get("outcome") == "correct" and d.get("kernel_pass") is True and d.get("full_pass") is True
        for d in decls
    )


class Store:
    def __init__(self, root):
        self.root = os.path.abspath(root)
        self.blobs_dir = os.path.join(self.root, "blobs")
        self.accounts_dir = os.path.join(self.root, "accounts")
        self.judgments_dir = os.path.join(self.root, "judgments")
        self.attempts_path = os.path.join(self.root, "attempts.jsonl")
        self.reviews_path = os.path.join(self.root, "reviews.jsonl")
        for d in (self.blobs_dir, self.accounts_dir, self.judgments_dir):
            os.makedirs(d, exist_ok=True)

    @contextmanager
    def _lock(self):
        import fcntl
        lock_path = os.path.join(self.root, ".store.lock")
        with open(lock_path, "a+b") as f:
            fcntl.flock(f.fileno(), fcntl.LOCK_EX)
            yield

    def put_blob(self, data):
        if isinstance(data, str):
            data = data.encode("utf-8")
        sha = sha256_bytes(data)
        sub = os.path.join(self.blobs_dir, sha[:2])
        os.makedirs(sub, exist_ok=True)
        dst = os.path.join(sub, sha)
        if not os.path.exists(dst):
            with tempfile.NamedTemporaryFile(dir=sub, delete=False) as f:
                tmp = f.name
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            os.chmod(tmp, 0o644)
            os.replace(tmp, dst)
        return sha

    def get_blob(self, sha):
        path = os.path.join(self.blobs_dir, sha[:2], sha)
        return open(path, "rb").read()

    def get_text(self, sha):
        return self.get_blob(sha).decode("utf-8")

    def put_account(self, akey, record):
        path = os.path.join(self.accounts_dir, akey + ".json")
        with self._lock():
            if os.path.exists(path):
                old = json.load(open(path, encoding="utf-8"))
                old.update(record)
                record = old
            _atomic_write_json(path, record)
        return record

    def get_account(self, akey):
        path = os.path.join(self.accounts_dir, akey + ".json")
        return json.load(open(path, encoding="utf-8")) if os.path.exists(path) else None

    def put_judgment(self, jkey, record):
        """Merge duplicate judgments by key."""
        path = os.path.join(self.judgments_dir, jkey + ".json")
        record = dict(record, judgment_key=jkey)
        record["verified"] = is_judgment_verified(record)
        with self._lock():
            if os.path.exists(path):
                old = json.load(open(path, encoding="utf-8"))
                merged_links = list({
                    canonical_json(x): x
                    for x in (old.get("linked_accounts", []) + record.get("linked_accounts", []))
                }.values())
                old.update(record)
                old["linked_accounts"] = merged_links
                old["verified"] = is_judgment_verified(old)
                record = old
            _atomic_write_json(path, record)
        return record

    def get_judgment(self, jkey):
        path = os.path.join(self.judgments_dir, jkey + ".json")
        return json.load(open(path, encoding="utf-8")) if os.path.exists(path) else None

    def all_judgments(self):
        out = {}
        if not os.path.isdir(self.judgments_dir):
            return out
        for fn in sorted(os.listdir(self.judgments_dir)):
            if fn.endswith(".json"):
                rec = json.load(open(os.path.join(self.judgments_dir, fn), encoding="utf-8"))
                out[rec["judgment_key"]] = rec
        return out

    def record_attempt(self, attempt_rec):
        with self._lock():
            with open(self.attempts_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(attempt_rec, sort_keys=True, ensure_ascii=False) + "\n")
                f.flush()
                os.fsync(f.fileno())
            try:
                os.chmod(self.attempts_path, 0o644)
            except OSError:
                pass

    def all_attempts(self):
        if not os.path.exists(self.attempts_path):
            return []
        return [json.loads(ln) for ln in open(self.attempts_path, encoding="utf-8") if ln.strip()]

    def record_review(self, *, account_sha256, module, reviewer, verdict, notes="", reviewed_at=None):
        """Record optional human prose review separately from kernel round-trip verification."""
        import time as _time
        rec = {
            "account_sha256": account_sha256,
            "module": module,
            "reviewer": reviewer,
            "verdict": verdict,
            "notes": notes,
            "reviewed_at": reviewed_at or round(_time.time(), 1),
        }
        with self._lock():
            with open(self.reviews_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(rec, sort_keys=True, ensure_ascii=False) + "\n")
                f.flush()
                os.fsync(f.fileno())
            try:
                os.chmod(self.reviews_path, 0o644)
            except OSError:
                pass
        return rec

    def reviews_by_account(self):
        by_acc = {}
        if not os.path.exists(self.reviews_path):
            return by_acc
        for ln in open(self.reviews_path, encoding="utf-8"):
            if ln.strip():
                r = json.loads(ln)
                by_acc.setdefault(r["account_sha256"], []).append(r)
        return by_acc

    def resolve_module_verifications(self, *, project_commit, module_hashes, grader_rev, grader_settings,
                                     import_graph=None, context_mode="signatures"):
        """Compute current verification status per module under `(grader_rev, grader_settings)`.

        Enforces:
        1. Only judgments matching `(project_commit, module_sha256, grader_rev, grader_settings)` count.
        2. Coverage belongs strictly to one account and one rebuild attempt (never unioned across attempts).
        3. In `--context accounts` mode, if an imported module's account is no longer verified under the
           current revision/settings, every direct and indirect dependent attempt is invalidated.
        """
        attempts = [
            a for a in self.all_attempts()
            if a.get("project_commit") == project_commit
            and a.get("context_mode", "signatures") == context_mode
            and a.get("module") in module_hashes
            and a.get("module_sha256") == module_hashes[a["module"]]
        ]
        judgments = self.all_judgments()

        # Attach current judgment for each attempt's rebuild_sha256 (if one exists at current grader_rev & settings)
        evaluated_attempts = {}
        for a in attempts:
            mod = a["module"]
            rsha = a.get("rebuild_sha256")
            jrec = None
            if rsha:
                jk = judgment_key(project_commit, a["module_sha256"], rsha, grader_rev, grader_settings)
                jrec = judgments.get(jk)
            entry = dict(a, current_judgment=jrec, invalidated=False, invalidation_reason=None)
            evaluated_attempts.setdefault(mod, []).append(entry)

        order = topo_order(import_graph, module_hashes.keys()) if import_graph else sorted(module_hashes.keys())
        status = {}
        valid_account_hashes_by_mod = {}

        def _attempt_score(att):
            outc = att["current_judgment"].get("outcomes") or {}
            return (outc.get("correct", 0), -outc.get("wrong", 0))

        for mod in order:
            mod_attempts = evaluated_attempts.get(mod, [])
            best = None
            valid_hashes = set()
            eligible = []
            for att in mod_attempts:
                gate_ok = bool((att.get("gate") or {}).get("admissible"))
                jrec = att["current_judgment"]
                if not gate_ok or jrec is None:
                    continue
                # Check chained-account dependency validity when in `accounts` mode
                if context_mode == "accounts":
                    imp_hashes = att.get("imported_account_hashes") or {}
                    bad_dep = None
                    for dep_mod, dep_acc_sha in sorted(imp_hashes.items()):
                        if dep_acc_sha not in valid_account_hashes_by_mod.get(dep_mod, set()):
                            bad_dep = dep_mod
                            break
                    if bad_dep is not None:
                        att["invalidated"] = True
                        att["invalidation_reason"] = "dependency %s verification overturned or changed" % bad_dep
                        continue
                eligible.append(att)
                if jrec.get("verified"):
                    valid_hashes.add(att["account_sha256"])
                    if best is None:
                        best = att
            valid_account_hashes_by_mod[mod] = valid_hashes
            # If not verified, pick single attempt with highest `correct` declaration count (never unioning!)
            chosen = best
            if chosen is None and eligible:
                chosen = max(eligible, key=_attempt_score)

            verified_by_model = {}
            attempts_by_model = {}
            for att in eligible:
                mslug = _model_slug(att.get("informalizer"))
                attempts_by_model.setdefault(mslug, []).append(att)
                if att["current_judgment"].get("verified") and mslug not in verified_by_model:
                    verified_by_model[mslug] = att

            verified_attempts = list(verified_by_model.values())
            partial_best = sorted(
                (
                    max(matts, key=_attempt_score)
                    for mslug, matts in attempts_by_model.items()
                    if mslug not in verified_by_model
                ),
                key=_attempt_score,
                reverse=True,
            )
            if chosen is not None and best is None:
                partial_best = [chosen] + [a for a in partial_best if a is not chosen]
            best_attempts_by_model = verified_attempts + partial_best

            status[mod] = {
                "module": mod,
                "module_sha256": module_hashes[mod],
                "verified": best is not None,
                "winning_attempt": chosen,
                "verified_attempts": verified_attempts,
                "best_attempts_by_model": best_attempts_by_model,
                "attempts": mod_attempts,
            }
        return status

    def regrade_offline(self, project, tc_dir, tools_dir, landrun, work_dir, *,
                        comparator_dir=None, grader_settings=None):
        """Regrade every saved rebuild offline with zero LLM calls under the current grader_revision."""
        current_rev = grader_version()
        settings = grader_settings or default_grader_settings(comparator_enabled=bool(comparator_dir))
        attempts = [
            a for a in self.all_attempts()
            if a.get("project_commit") == project.commit and a.get("rebuild_sha256")
            and a.get("module") in project.modules
        ]
        # Group distinct rebuilds needing a judgment under (current_rev, settings)
        needed_by_mod = {}
        for a in attempts:
            mod = a["module"]
            msha = project.module_sha256(mod)
            if a.get("module_sha256") != msha:
                continue
            rsha = a["rebuild_sha256"]
            jk = judgment_key(project.commit, msha, rsha, current_rev, settings)
            if self.get_judgment(jk) is None:
                needed_by_mod.setdefault(mod, set()).add(rsha)

        regraded_count = 0
        if needed_by_mod:
            mods_to_prep = sorted(needed_by_mod.keys())
            prepared = prepare_modules(
                project, tc_dir, tools_dir, work_dir, mods_to_prep,
                landrun=landrun, compile_challenge=bool(comparator_dir),
            )
            for mod in mods_to_prep:
                prep_item = prepared[mod]
                msha = prep_item["sha256"]
                cand_inputs = []
                for rsha in sorted(needed_by_mod[mod]):
                    code_bytes = self.get_blob(rsha)
                    cand_inputs.append(("r_" + rsha[:16], code_bytes, True))
                out_dir = os.path.join(work_dir, "regrade", mod.replace(".", "_"))
                records, _ = grade_candidates(
                    project, tc_dir, tools_dir, landrun, work_dir, prep_item, cand_inputs, out_dir,
                    comparator_dir=comparator_dir,
                )
                for rsha in sorted(needed_by_mod[mod]):
                    cname = "r_" + rsha[:16]
                    grec = records[cname]
                    jk = judgment_key(project.commit, msha, rsha, current_rev, settings)
                    decls = declaration_records_from_grade(grec, rsha)
                    jrec = {
                        "project_commit": project.commit,
                        "module": mod,
                        "module_sha256": msha,
                        "rebuild_sha256": rsha,
                        "grader_revision": current_rev,
                        "grader_settings": settings,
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
                    }
                    self.put_judgment(jk, jrec)
                    regraded_count += 1
        return {"grader_revision": current_rev, "regraded_rebuilds": regraded_count}

    def export_qed_codex(self, out_dir, *, project_commit, grader_rev, grader_settings, module_hashes,
                         import_graph=None, context_mode="signatures", only_fully_verified=True,
                         all_models=True):
        """Export QC-passing, round-trip-verified accounts in batches for QED Codex (design section 7).

        - Stamped with Dragoman provenance, model pair, verified/total counts, grader revision, and rebuild SHA-256.
        - Headline verification counters count ONLY declarations whose outcome is `correct`.
        - Declarations whose outcome is `not_decided` are displayed apart as `undecided`, distinct from `wrong`.
        - Optional human prose reviews are attached separately from kernel verification.
        """
        out_dir = os.path.abspath(out_dir)
        os.makedirs(out_dir, exist_ok=True)
        statuses = self.resolve_module_verifications(
            project_commit=project_commit,
            module_hashes=module_hashes,
            grader_rev=grader_rev,
            grader_settings=grader_settings,
            import_graph=import_graph,
            context_mode=context_mode,
        )
        reviews_map = self.reviews_by_account()

        exported_modules = []
        modules_exported = 0
        tot_verified = 0
        tot_decls = 0
        tot_undecided = 0
        tot_wrong = 0
        fully_verified_mods = 0

        for mod in sorted(statuses):
            st = statuses[mod]
            if only_fully_verified:
                if not st["verified"]:
                    continue
                candidates = st["verified_attempts"] if all_models else (
                    [st["winning_attempt"]] if st["winning_attempt"] is not None else []
                )
            else:
                raw_cands = st["best_attempts_by_model"] if all_models else [st["winning_attempt"]]
                candidates = [a for a in raw_cands if a is not None]

            export_idx = 0
            for att in candidates:
                jrec = att["current_judgment"]
                decls = jrec.get("declarations", [])
                # Rule 3A: headline verified counts ONLY outcome == "correct".
                correct_decls = [
                    {
                        "name": d["name"],
                        "kind": d["kind"],
                        "statement_pass": d["statement_pass"],
                        "kernel_pass": d["kernel_pass"],
                        "rebuild_sha256": d["rebuild_sha256"],
                    }
                    for d in decls if d.get("outcome") == "correct"
                ]
                undecided_decls = [
                    {
                        "name": d["name"],
                        "kind": d["kind"],
                        "statement_pass": d["statement_pass"],
                        "kernel_pass": d["kernel_pass"],
                        "note": d.get("note"),
                    }
                    for d in decls if d.get("outcome") == "not_decided"
                ]
                wrong_decls = [
                    {
                        "name": d["name"],
                        "kind": d["kind"],
                        "statement_pass": d["statement_pass"],
                        "kernel_pass": d["kernel_pass"],
                        "status": d.get("status"),
                    }
                    for d in decls if d.get("outcome") == "wrong"
                ]
                if not only_fully_verified and not correct_decls and decls:
                    continue

                acc_sha = att["account_sha256"]
                acc_md = self.get_text(acc_sha)
                mslug = _model_slug(att.get("informalizer"))
                rel_mod = mod.replace(".", os.sep)
                rel_stem = rel_mod if export_idx == 0 else f"{rel_mod}--{mslug}"
                md_path = os.path.join(out_dir, "modules", rel_stem + ".md")
                meta_path = os.path.join(out_dir, "modules", rel_stem + ".json")
                os.makedirs(os.path.dirname(md_path), exist_ok=True)
                with tempfile.NamedTemporaryFile(dir=os.path.dirname(md_path), mode="w", encoding="utf-8", delete=False) as f:
                    tmp_md = f.name
                    f.write(acc_md)
                    f.flush()
                    os.fsync(f.fileno())
                os.chmod(tmp_md, 0o644)
                os.replace(tmp_md, md_path)

                att_verified = bool(jrec.get("verified"))
                mod_record = {
                    "origin": "dragoman-roundtrip",
                    "license": "CC-BY-4.0",
                    "project_commit": project_commit,
                    "module": mod,
                    "module_sha256": st["module_sha256"],
                    "account_sha256": acc_sha,
                    "rebuild_sha256": att["rebuild_sha256"],
                    "grader_revision": grader_rev,
                    "context_mode": context_mode,
                    "imported_account_hashes": att.get("imported_account_hashes") or {},
                    "models": {
                        "informalizer": att.get("informalizer"),
                        "informalizer_reported_id": att.get("informalizer_reported_id"),
                        "reformalizer": att.get("reformalizer"),
                        "reformalizer_reported_id": att.get("reformalizer_reported_id"),
                    },
                    "module_verified": att_verified,
                    "counts": {
                        "verified": len(correct_decls),
                        "total": len(decls),
                        "undecided": len(undecided_decls),
                        "wrong": len(wrong_decls),
                    },
                    "verified_declarations": correct_decls,
                    "undecided_declarations": undecided_decls,
                    "wrong_declarations": wrong_decls,
                    "comparator_strict": jrec.get("comparator_strict"),
                    "human_reviews": reviews_map.get(acc_sha, []),
                }
                _atomic_write_json(meta_path, mod_record)

                exported_modules.append({
                    "module": mod,
                    "model": att.get("informalizer"),
                    "model_slug": mslug,
                    "account_path": "modules/" + rel_stem + ".md",
                    "record_path": "modules/" + rel_stem + ".json",
                    "account_sha256": acc_sha,
                    "rebuild_sha256": att["rebuild_sha256"],
                    "module_verified": att_verified,
                    "verified": len(correct_decls),
                    "total": len(decls),
                    "undecided": len(undecided_decls),
                    "wrong": len(wrong_decls),
                })
                if export_idx == 0:
                    modules_exported += 1
                    tot_verified += len(correct_decls)
                    tot_decls += len(decls)
                    tot_undecided += len(undecided_decls)
                    tot_wrong += len(wrong_decls)
                    if st["verified"]:
                        fully_verified_mods += 1
                export_idx += 1

        batch = {
            "origin": "dragoman-roundtrip",
            "license_accounts": "CC-BY-4.0",
            "license_code": "MIT",
            "project_commit": project_commit,
            "grader_revision": grader_rev,
            "grader_settings": grader_settings,
            "context_mode": context_mode,
            "headline": {
                "modules_exported": modules_exported,
                "accounts_exported": len(exported_modules),
                "modules_fully_verified": fully_verified_mods,
                "declarations_verified": tot_verified,
                "declarations_total": tot_decls,
                "declarations_undecided": tot_undecided,
                "declarations_wrong": tot_wrong,
            },
            "modules": exported_modules,
        }
        _atomic_write_json(os.path.join(out_dir, "batch.json"), batch)
        return batch
