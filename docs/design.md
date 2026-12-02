# Dragoman: design

Architecture and soundness specification. Part of QED Codex.

## 1. What it does

The tool takes a Lean 4 project at a pinned commit and writes an English account of each module. It checks every account by a round trip, the method of Dragoman Bench (`qed-codex/dragoman-bench`):

1. A model (the informalizer) reads the module and writes an account in English, with no Lean code in it.
2. A model (the reformalizer, the same one or another) reads only the account and the reference material and writes the module again in Lean.
3. The grader compiles that Lean in a sandbox and compares each rebuilt declaration with the original in the Lean kernel.

An account is **verified** for a declaration when the rebuilt declaration is correct under the benchmark's rule (its `docs/equivalence.md`): identical, the same after unfolding, or proven equal. The tool keeps every account with its record. Readers see which accounts are verified and which declarations they cover.

A round trip shows that the account carries what is needed to rebuild the declaration. It does not show that every sentence of the account is true: a rebuilding model can pass over a false aside in otherwise accurate English. So the public record of a verified declaration names the declaration and the rebuild that matched it (by content hash), and a person's review of the prose, where there is one, is recorded apart from it.

Nothing about a project is written into the tool. The RH archive is the first project, the projects in `anthropics/formal-math` are next, and any Lake project on a supported Lean version (section 4) can follow.

## 2. Input: a project

A project is a git URL and a commit, or a local folder. The tool reads:
- `lean-toolchain`, `lakefile.toml` or `lakefile.lean`, and `lake-manifest.json`: the Lean version, the dependencies and the project's own libraries, so the modules;
- where present, the Palomar files (`formalization.yaml`, `comparator.json`, `Challenge.lean`, `Solution.lean`), which name the main results and the Comparator settings;
- an optional focus: a list of modules or declarations. The tool then works on their import closure only.

## 3. Build

The project is built with its own toolchain and manifest, with Mathlib's cache where the project uses Mathlib. A user may supply a pre-built `.lake` folder instead. The build record (time, CPU, memory per module) is kept, as in the benchmark's Gate 0.

Builds of large projects are the main cost before any model call: the RH archive has 175,187 project files, and the benchmark's Phase A rate (24.9 CPU seconds per module) puts the 174,063 modules beyond Phase A at about 1,205 CPU hours. A published build cache per project and commit avoids paying it more than once.

## 4. Lean tools per toolchain

The grader's Lean tools (`listdecls`, `rtelab`, `rtcheck`, the Comparator stand-ins) use Lean's internals, and a compiled module can be read only by the Lean version that wrote it. So the tool builds its Lean tools with each project's toolchain, from one source kept working across the supported versions, and tests them on each version. `lean4export` is built for the same Lean version, at the revision Comparator's tag for that version pins where such a tag exists. Supported versions start at v4.32.0, the oldest pin in `formal-math` (`percolation/`, at commit `795efb8`).

## 5. One module, one job

Once the project is built, modules are independent in the default mode and may run in parallel:
1. **Inputs**, as the benchmark makes them: the source without imports and comments, the list of its declarations, and the context pack (each declaration the module uses, with three unused ones of the same file, none marked).
2. **Informalize**, with the benchmark's prompt.
3. **Account gate**: non-empty prose, no fenced code blocks, and no long runs of copied Lean tokens. If an informalization exhausts its output limit with empty text, skip the paid repair turn.
4. **Reformalize**, with the benchmark's prompt, once or more (setting).
5. **Grade** each rebuild with stages 1 to 7 of the benchmark's grader. Record the outcome (`correct`, `wrong` or `not_decided`) and both kernel metrics per declaration (section 7). Apply `comparator_strict` to the theorems named in the Comparator settings.
6. **Record**: one JSON Lines record per attempt, with the account in Markdown.

A module whose account fails can be tried again, with another sample or another model, up to a per-module limit. Coverage belongs to one account and one attempt. If one attempt rebuilds A and misses B, and another rebuilds B and misses A, neither covers the module, and the two are not added together. Each attempt's counts of `correct`, `wrong` and `not_decided` are kept and shown.

**Reference material.** By default, the reformalizer receives the Lean type signatures of imported declarations (the benchmark's context pack), keeping each module independent, parallelizable, and directly comparable with the benchmark. Chained English accounts of imported modules may be selected as an optional mode (`--context accounts`) so that accounts read as one continuous text. In that mode, modules run in dependency order and each attempt records the content hashes of the imported accounts it received; if regrading overturns an imported account's verification, verification is invalidated for every direct and indirect dependent until a new attempt passes against current imports.

## 6. Models, keys and cost

- The user supplies API keys through environment variables or a literal credentials file. A key never enters a sandbox.
- Call each closed vendor's API directly (`anthropic`, `openai`, `gemini`), and support `openrouter` and `openai-compatible` endpoints (including Mistral, DeepSeek, and self-hosted open-weight models). Stream responses using server-sent events (SSE) and record the model ID each response reports.
- Before the run, print token and cost estimates by module and for the run using the selected models and prices.
- Before opening any model HTTP request, including a retry, calculate its worst-case charge from billable input, the enforced output limit and applicable prices. In one atomic ledger update, check that settled spend plus all outstanding reservations plus this charge fits within `--cap <usd>` (and any per-provider caps), then persist the charge to disk as `in_flight`. If the charge cannot be bounded, the reservation cannot be persisted, or the request would exceed the cap, halt before sending it.
- Log each call's tokens and cost. Settle the reservation and record actual spend in one update when usage is known. After an interruption, retain unresolved reservations at their worst-case charge. Resume from the same ledger. Halt at the cap on both fresh and resumed runs.

## 7. Results, batch export and display

Store the account, reference pack and each rebuild by SHA-256. Key the account by project commit, module source hash, prompt version, models and sample. Key the grader's judgment by `(project_commit, module_sha256, rebuild_sha256, grader_revision, grader_settings)`, where the revision is the benchmark grader's source hash.

Record both kernel metrics from the grader for every declaration in each attempt. `statement_pass` records whether the rebuilt statement matches. `kernel_pass` records the grader's full verdict on whether the declaration passes. Preserve both values alongside the declaration name and outcome, linked to the account and the exact rebuild hash. Merge duplicate judgments by key and skip a module already verified for that key unless asked to grade it again.

When the grader revision changes, regrade every saved rebuild offline with zero model calls. Only judgments under the current revision and settings count toward current verification. Apply the dependency invalidation rule in section 5 if a judgment is overturned in chained-account mode.

Accounts that pass quality control and round-trip kernel verification export to QED Codex in batches via pull request, clearly identified as Dragoman round-trip-verified accounts with their model pair, verified/total declaration counts, grader revision and matching rebuild SHA-256, without requiring manual per-account pre-read before export. Human review of the prose remains optional and is recorded separately.

Headline verification counters count only declarations whose outcome is `correct`. On module records, declarations whose outcome is `not_decided` (such as checker time or heartbeat exhaustion without a mismatch) are displayed apart as undecided, never counted as verified and kept distinct from statement or definition mismatches (`wrong`). Accounts are published under CC BY 4.0, code under MIT.

## 8. Safety

Run every model-generated Lean rebuild and every untrusted upstream Lake build in a sandbox with private Linux namespaces, chroot, cgroup limits, tmpfs and landrun, with zero capabilities and zero network access. Bound memory, tasks, CPU time, wall-clock time and disk use. Treat supplied build caches as untrusted too. Trusted grader processes never load candidate `.olean` files. Derive verification only from kernel replay of `lean4export` output (`rtcheck`) and Comparator's strict check (`comparator_strict`) where applicable.

## 9. Repositories

`qed-codex/dragoman` houses the reusable round-trip pipeline, sandboxed Lake builder, multi-toolchain Lean tools (`listdecls`, `rtelab`, `rtcheck`, shims), Comparator port, prompt templates, content-addressed store, and loopback desk worker. `qed-codex/dragoman-bench` pins this core and maintains the calibration items, mutants, model shootout matrix, and benchmark reports.

## 10. Gates

These are Dragoman's verification and release gates, calibrated against `qed-codex/dragoman-bench` Gate 2:

- **Gate 0, no model calls.**
  - The tool reproduces the benchmark's Gate 0 results on the six Phase A items with its own code.
  - It builds one `formal-math` project on that project's toolchain and grades the project's own modules as identity candidates.
  - On every supported toolchain, its Lean tools pass the benchmark's checker self-test. Reproducing old grades and passing identity checks is not enough, so the self-test includes a statement changed to another with the same value (the car and the suit), propositions swapped between the fields of a value, and a block of inductive types graded at a kernel budget too small for it, every type of which must come out not decided.
  - On each toolchain, a rebuild that changes what a public definition computes must fail the full kernel check even if its statement matches.
- **Gate 1.** One model pair on the RH archive's Phase A closure (1,116 modules), with the cap set from the estimate, and ten accounts read by hand.
- **Gate 2.** Public release: a command to run a project and a published build cache for the RH archive.
