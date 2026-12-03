# Dragoman

Verified English accounts of Lean 4 projects. For each module, a model writes an English account. A model, the same one or another, rebuilds the module from the account and the reference material alone. The grader checks, with the Lean kernel, whether the rebuilt statements and definitions match the originals. Any Lake project on a supported Lean version (`>= v4.32.0`) can go in at a pinned commit: the proof archive for the Riemann Hypothesis first, then the projects in `anthropics/formal-math`.

Part of QED Codex. Independent project. Not affiliated with any AI vendor.

## Status

Gate 0 (multi-toolchain environment, sandboxed project builder, and grader verification at `$0.00` model spend) is complete (`results/gate-0/REPORT.md`):

- **Multi-toolchain Lean tools and checker self-tests (`results/gate-0/selftest-*.json`):** `listdecls`, `rtelab`, `rtcheck` and `lean4export` build cleanly and pass all `69 / 69` admission checks and `145 / 145` checker cases across `v4.32.0`, `v4.33.0-rc2`, `v4.33.0` and `v4.33.1`, including tight-budget mutual inductive blocks (`not_decided`), swapped field propositions, and changed public-definition bodies (`kernel_pass: false`).
- **Benchmark Gate 0 reproduction (`results/gate-0/phase-a-reproduction.json`):** Reproduces `qed-codex/dragoman-bench` Gate 0 byte-for-byte on all six RH Phase A items (`M02`, `M03`, `M06`, `M07`, `M09`, `M10`), passing all `52 / 52` identity and mutant checks (`batch == single`, plus Comparator strict checks on theorem anchors `M07` and `M09`).
- **Upstream `formal-math` build and identity verification (`results/gate-0/zeta23-build.json`, `results/gate-0/zeta23-identity.json`):** Builds `anthropics/formal-math` (`zeta23`, `leanprover/lean4:v4.33.0-rc2`, `316` compiled modules) inside the networkless Linux sandbox and grades all `314 / 314` mathematical modules (`5,054 / 5,054` target declarations `correct`, `0` `wrong`, `0` `not_decided`), including Palomar `Comparator` strict verification of `Solution` against `Challenge` across all 17 headline theorems.
- **Pre-run Gate 1 Phase A estimates (`results/gate-0/phase-a-estimates.json`):** Extracts targets and context packs across all `1,109` mathematical modules of the `1,116`-module RH Phase A closure at `$0.00` (`$7.38` expected 1-pass USD for `deepseek/deepseek-v4.1-flash-1017` self-round-trip).

Its method and calibration come from Dragoman Bench (`qed-codex/dragoman-bench`), which measures how well models write and read such accounts.

## Command-line interface

```bash
pip install -e .
dragoman inspect --project <lake-project> [--focus <module-or-decl> ...]
dragoman build-tools --toolchain leanprover/lean4:v4.33.1 --work <work-dir>
dragoman selftest --toolchain leanprover/lean4:v4.33.1 --work <work-dir> --landrun <path>
dragoman build --project <lake-project> --work <work-dir> --landrun <path> [--mathlib-cache]
dragoman prepare --project <lake-project> --work <work-dir> --out-dir <prepared-dir>
dragoman grade-identity --project <lake-project> --work <work-dir> --landrun <path> --out <out-dir>
dragoman estimate --project <lake-project> --work <work-dir> --informalizer <model> --reformalizer <model>
dragoman run --project <lake-project> --work <work-dir> --store <store-dir> --landrun <path> --informalizer <model> --reformalizer <model> --cap <usd>
dragoman regrade --project <lake-project> --work <work-dir> --store <store-dir> --landrun <path>
dragoman export --project <lake-project> --store <store-dir> --out <bundle-dir>
dragoman desk --project <lake-project> --work <work-dir> --store <store-dir> --landrun <path> --cap <usd> [--packages-config <path>]
```

## Layout

- `dragoman/`: Python package (`project`, `toolchain`, `sandbox`, `inputs`, `lean_lex`, `metrics`, `prompts`, `grade`, `store`, `pipeline`, `client`, `desk`, `cli`, `selftest`), Lean tools (`dragoman/lean/`: `ListDecls.lean`, `RtElab.lean`, `RtCheck.lean`, shims) and Comparator ports (`dragoman/comparator/`).
- `config/models.json`: model endpoints, context limits and per-token pricing.
- `prompts/`: versioned informalization, reformalization and account-repair prompt templates.
- `docs/`: `docs/design.md` (architecture, soundness invariants and gates) and `docs/equivalence.md` (statement and kernel equivalence rules).
- `tests/`: offline unit, content-addressed store, transitive invalidation, spend-cap and privacy tests (`tests/test_unit.py`).
- `results/gate-0/`: Gate 0 verification records and `REPORT.md`.

## Licence

Code: MIT (see `LICENSE`). Text, including accounts and reports: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
