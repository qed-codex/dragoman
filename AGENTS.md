# AGENTS.md — Dragoman

Engineering and design rules for Dragoman (`dragoman/`, `docs/`, `prompts/`, and `tests/`).

## Overview
Dragoman generates Lean-kernel-verified English accounts of pinned Lean 4 / Lake projects (`MIT` code, `CC-BY-4.0` text), starting with `leanprover-community/riemann-hypothesis` and `formal-math` (`Lean >= v4.32.0`). Keep the single reusable core (`dragoman/`) cleanly shared rather than duplicating `grade.py`, `RtElab.lean`, `RtCheck.lean`, or prompt templates across repositories.

---

## Attribution, Privacy & Repository Hygiene (Non-Negotiable)

1. **Zero AI or vendor self-attribution:**
   - **Never** credit, disclose, or name any AI model, assistant, tool, or vendor as author, designer, developer, or reviewer anywhere in `README.md`, `docs/`, source comments, reports, commit messages, or git trailers (`Co-Authored-By`, etc.).
   - Model and vendor names appear **strictly** as evaluated/configured pipeline subjects (and in required provenance metadata on generated accounts), or when naming upstream benchmark corpora (e.g., repository URLs).
2. **Commit identity & zero local path leaks:**
   - Author and commit strictly as `dial481 <248182468+dial481@users.noreply.github.com>` with no trailers.
   - Never commit host or container paths (`/home/...`, `/Users/...`, `/tmp/...`), API keys, email addresses other than the noreply address above, or compiled `.olean`/`.ilean`/cache artifacts.
3. **Concise living specs:**
   - Keep `docs/design.md` clean, structured, and direct. Never stack reverse-chronological `"What changed from v0.X..."` blocks at the top of design specs—git history records prior drafts.

---

## Core Architectural & Soundness Invariants

1. **Untrusted elaboration & kernel replay:**
   - Every model-generated Lean rebuild—and every untrusted upstream Lake project build—runs strictly inside the isolated Linux namespace + `chroot` + `cgroup` + `tmpfs` + `landrun` sandbox with zero capabilities and zero network access.
   - Never load candidate `.olean` files into a trusted grader process; derive verification strictly from kernel replay of `lean4export` (`rtcheck`) and `Comparator` (`comparator_strict`), keyed by `(project_commit, module_sha256, rebuild_sha256, grader_revision, grader_settings)`.
2. **Invalidation & honest provenance:**
   - Coverage belongs to a single account and a single rebuild attempt—never union passing declarations across separate failed attempts.
   - When the grader revision changes, re-grade saved rebuilds offline with zero LLM calls; if an imported account's verification is overturned (when chained accounts are enabled), invalidate downstream accounts that depended on it.
   - Record the content hash of the matching rebuild alongside every verified declaration, keeping optional human prose review explicitly separate from kernel round-trip verification.
3. **Direct vendor APIs & pre-call spend reservation:**
   - Call closed frontier vendors' native APIs directly (plus OpenAI-compatible endpoints for self-hosted/open-weight models), print pre-run token/cost estimates, persist `in_flight` worst-case spend reservations to disk before opening any HTTP request, stream responses via SSE, and halt strictly at `--cap <usd>`.
