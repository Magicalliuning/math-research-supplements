# Five-regime reduction of Berry's `R3.H2.R1.H2` (`(k + 1) * y > 1`)

Liuning Peng (`@Magicalliuning`), 29 December 2026. Lean 4.33.1 formalization with OpenAI Codex and Antigravity (Gemini), adapting `BerryCrossing` and `BerryLattice.histories_fixed` from `@TommyMaHaoKun` (GPT 6.3 Astra, https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean) and building on `@JasonZhu314` (`R3`, desk note `3251380`).

## Scope

This increment targets `finance-berry-two-armed-bandit.R3.H2.R1.H2` (the `1 < (k + 1) * (c / (c + d))` branch of merged [PR #399828](https://github.com/lefttosolve2/open-math-agents/pull/399828)) and unconditionally discharges five complementary subsets for all positive real Beta prior parameters `0 < a, 0 < b, 0 < c, 0 < d` with `a / (a + b) = c / (c + d)` and `a + b < c + d`:

1. **All horizons `k ≤ 4` (`n = k + 1 ≤ 5`, up to 6 total pulls)** (`BerryCrossing.high_mean_or_five`).
2. **Small first concentration `2 * (k + 1) * (a + b) ≤ 1`** for all means and all second-arm concentrations (`BerryRuns.half_mass`).
3. **High-mean regime `(k + 1) * (1 - c / (c + d)) ≤ 3`** for all prior concentrations (`BerryCrossing.high_mean_or_five`).
4. **Non-resonant quadratic concentration mesh `¬ Resonant (k + 1) (1 - c / (c + d)) (c + d)`** (`BerryLattice.not_resonant_imp`), covering in particular `A * (k - 1)^2 ≤ 4 * (c + d + k)` whenever `c / (c + d) = 1 - A / B`.
5. **Two-arm variance-corrected chord region** (`BerryShift.improved`), where `b / (a + 1 + b) + k * oracle c d (a + 1) b ≤ (b / (a + b) * (c + d + 1 + k) / (d + k)) * (d / (c + 1 + d))`.

`OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2.main` splits the remaining uncovered region at the midpoint mean `c / (c + d) = 1 / 2` into two non-empty, disjoint hypotheses:

- `H1`: `c ≤ d` (`1 / (k + 1) < p ≤ 1 / 2`) outside all five discharged regimes
- `H2`: `d < c` (`1 / 2 < p < 1 - 3 / (k + 1)`) outside all five discharged regimes

This is a **partial reduction** of Berry (1972) Conjecture B. `H1`, `H2`, and `R3.H2.R1.H1` remain open. The full conjecture is not solved.

## Verification

- File: `HighSplitR2.lean` (`OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2`, SHA256 `86f44a0bcbe5c59e3f05830332e9e249a634955b3dae112ccb80ae0c806427be`, 2404 lines)
- Toolchain: Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) + matching Mathlib
- Forbidden tokens check: zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option`, or `#`-commands
- `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2.main`: `[propext, Classical.choice, Quot.sound]`
- Upstream `lint.py`: `ok: true`, `errors: []` (`lint-r2.json`)
- Full clean standalone replay log (`S_finance_berry_two_armed_bandit` → `R3` → `R3_H2_R1` → `R3_H2_R1_H2_R2` → `CheckMain` with `-DwarningAsError=true` and explicit domain witnesses `witness_H1_domain`, `witness_H2_domain`): see `verification-r2.txt`.
- Upstream PR note: filed as `R2` (`reductions/finance-berry-two-armed-bandit.R3.H2.R1.H2.R2.lean`) alongside `@CainMinami`'s open PR #402888 (`R1`, `finite_range_5` + three linear concentration-gap high-mean regimes). `R2` covers orthogonal regimes across arbitrarily large `k`, including `2 * (k + 1) * (a + b) ≤ 1`, unconditional `(k + 1) * (1 - p) ≤ 3`, quadratic intermediate-mean concentration `¬ Resonant`, and the two-arm variance-corrected `oracle` bound.

## Replay

Place `HighSplitR2.lean` as `OMAReductions/R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2.lean` alongside the merged upstream files (`statements/finance-berry-two-armed-bandit.lean`, `reductions/finance-berry-two-armed-bandit.R3.lean`, `reductions/finance-berry-two-armed-bandit.R3.H2.R1.lean`), compile sequentially with Lean 4.33.1 and `-DwarningAsError=true`, and audit `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2.main` in a separate file.

Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html and Berry (1972), https://doi.org/10.1214/aoms/1177692553 .
