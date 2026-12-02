# Gate 0 report

Grader revision: `4193f440a716e6c6`.
Model calls: 0 (`$0.00`).

## 1. Multi-toolchain Lean tools and checker self-tests

| Toolchain | Lean version | Admission cases | Checker cases | Tight-budget mutual block (`RT.BlockA`, `RT.BlockB`) | Public def changed value fails `kernel_pass` | All pass |
|---|---|---:|---:|---|---|---|
| `v4.32.0` | `Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)` | 69/69 | 145/145 | `not_decided` / `not_decided` | yes | yes |
| `v4.33.0-rc2` | `Lean (version 4.33.0-rc2, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)` | 69/69 | 145/145 | `not_decided` / `not_decided` | yes | yes |
| `v4.33.0` | `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)` | 69/69 | 145/145 | `not_decided` / `not_decided` | yes | yes |
| `v4.33.1` | `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` | 69/69 | 145/145 | `not_decided` / `not_decided` | yes | yes |

## 2. Benchmark Gate 0 reproduction on the six Phase A items

Archive (`leanprover-community/riemann-hypothesis` at `40e56bab026552e089d7afcfeff08d2defb9c005`): 175,187 project modules; Phase A import closure union: 1,116 modules.

| Item | Module | Public targets | Private | Inputs byte-identical | Context & challenge build | Mutants passed | Batch = single | Comparator strict | Pass |
|---|---|---:|---:|---|---|---:|---|---|---|
| `M02` | `Formalism.LocalRingCardinality.RhoDetPrimeEqMuTildeMulChiPow` | 27 | 0 | yes | yes | 9/9 | yes | `n/a (def anchor)` | yes |
| `M03` | `Formalism.SatakeDualWeyl.Statement` | 113 | 0 | yes | yes | 9/9 | yes | `n/a (def anchor)` | yes |
| `M06` | `Formalism.RealPlaceAnalysis.StatementE` | 9 | 0 | yes | yes | 8/8 | yes | `n/a (def anchor)` | yes |
| `M07` | `ReciprocityTheory.ReductiveGroups.ArithmeticGeometry.BirationalGeometry.ToroidalCompactification.BCTools` | 18 | 6 | yes | yes | 11/11 | yes | `pass` | yes |
| `M09` | `Development.AbelianVarietyTheory.Definitions.Divisors.T2SpaceGeneralLinearGroup` | 22 | 0 | yes | yes | 7/7 | yes | `pass` | yes |
| `M10` | `Development.AutomorphicArithmetic.Foundations.LocalLanglands.IsRecTOfIsRec` | 11 | 0 | yes | yes | 8/8 | yes | `n/a (def anchor)` | yes |

## 3. `formal-math` project build and identity-candidate verification (`zeta23`)

- Upstream repository: `https://github.com/anthropics/formal-math` (`zeta23` at `db8472ee0fe3ebea21765160a6e3a04f5eaba4c5`).
- Toolchain: `leanprover/lean4:v4.33.0-rc2`.
- Sandboxed Lake build (with Mathlib cache): 4025.2 s wall, 11745.5 s CPU, peak RSS 8,910,464 KiB, 316 modules compiled.
- Mathematical modules graded as identity candidates: **314/314 passed** (5,054/5,054 target declarations `correct`, 0 `wrong`, 0 `not_decided`).
- Reference `sorry`-stubbed challenge specification modules excluded: `Challenge`.
- Metaprogramming/tactic modules excluded from candidate elaboration: `Zeta23.FromPNTPlus.Tactic.AdditiveCombination` (macro, syntax, elab or simproc command).
- Palomar `comparator.json` strict check on `Solution` (17 headline theorems against `Challenge`): **`pass`**.

## 4. Pre-run Gate 1 cost estimates on the RH Phase A closure

Prepared across all 1,109 non-metaprogramming modules of the 1,116-module Phase A closure (1,106 declaration-bearing modules and 3 zero-declaration barrel modules; 7 tactic/metaprogramming modules excluded). Model calls: 0 (`$0.00`); full record in `results/gate-0/phase-a-estimates.json`.

| Informalizer | Reformalizer | Expected 1-pass USD | Worst-case max-output USD |
|---|---|---:|---:|
| `deepseek/deepseek-v4.1-flash-1017` | `deepseek/deepseek-v4.1-flash-1017` | `$7.3758` | `$87.9177` |
| `mistral-large-4` | `deepseek/deepseek-v4.1-flash-1017` | `$27.2983` | `$205.8211` |
| `claude-opus-5-5` | `deepseek/deepseek-v4.1-flash-1017` | `$190.8143` | `$2929.8927` |
| `gpt-6.2-astra` | `deepseek/deepseek-v4.1-flash-1017` | `$377.5990` | `$5815.6993` |
