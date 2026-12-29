# Uniform rare-success theorem for Berry's two-armed bandit (`16 * N * y ≤ 1`)

Liuning Peng (`@Magicalliuning`), 29 December 2026. Lean 4.33.1 formalization with Antigravity (Gemini), formalized from the unformalized proof manuscript by `@PythonProgrammer77` (Left to Solve parent desk note `3329362`, https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4), building on `@JasonZhu314` (`R3`, desk note `3251380`), `@TommyMaHaoKun` (`R1.H1.R1`), and the low-mean shortfall method of `@Magicalliuning` (desk note `3320010`).

## Scope

This increment proves, for all positive real Beta prior parameters `0 < a, 0 < b, 0 < c, 0 < d` with `a + b ≤ c + d` and `c / (c + d) ≤ a / (a + b)`, and all finite horizons `N : ℕ` (`N + 1` total pulls),

```lean
16 * (N : ℝ) * (c / (c + d)) ≤ 1 → pullSecond N a b c d ≤ pullFirst N a b c d
```

with **no upper restriction on prior masses** (`rare_success`, private helper inside `RareSuccess.lean`).

Using this theorem, `OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1.main` reduces `finance-berry-two-armed-bandit.R3.H2.R1.H1` (from merged [PR #399828](https://github.com/lefttosolve2/open-math-agents/pull/399828), the `(k + 1) * (c / (c + d)) ≤ 1` branch) to two remaining intervals:

- `H1`: `1 < 16 * (k + 1) * (c / (c + d))` and `4 * (k + 1) * (c / (c + d)) ≤ 1`
- `H2`: `1 < 4 * (k + 1) * (c / (c + d))` and `(k + 1) * (c / (c + d)) ≤ 1`

This is a **partial reduction** of Berry (1972) Conjecture B. `H1`, `H2`, and `R3.H2.R1.H2` (`(k + 1) * p > 1`) remain open. The full conjecture is not solved.

## Verification

- File: `RareSuccess.lean` (`R1` namespace, SHA256 `769f5c9f0a9f03cabff3a24294012e001e50bbac3953bba5a6fc458f61fd3a54`, 2464 lines) and `RareSuccessR2.lean` (`R2` namespace, 2-line rename `_R1` → `_R2`, SHA256 `62b226a162eaf3471402380893c42821965ebce46b458267183d55770592489d`)
- Toolchain: Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) + matching Mathlib
- Forbidden tokens check: zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option`, or `#`-commands
- `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1.main` and `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R2.main`: `[propext, Classical.choice, Quot.sound]`
- Upstream `lint.py`: `ok: true`, `errors: []` (`lint.json` for `R1`, `lint-r2.json` for `R2`)
- Full clean standalone replay log (`S_finance_berry_two_armed_bandit` → `R3` → `R3_H2_R1` → `R3_H2_R1_H1_R{1,2}` → `CheckMain`): see `verification.txt` and `verification-r2.txt`.
- Upstream PR note: submitted as `R2` (`reductions/finance-berry-two-armed-bandit.R3.H2.R1.H1.R2.lean`) to avoid colliding with `@CainMinami`'s open PR #402700 (`R1`, `k ≤ 16` + quadratic no-switch region). The two results are orthogonal: `16 * N * y ≤ 1` holds for all `N : ℕ` and all positive real Beta prior masses (including arbitrarily large `k` and close concentrations).

## Proof outline (1D Beta `intervalIntegral`)

1. Basic monotonicity, free-information floor (`free_info_floor`), and matched-history comparison (`matched_after_success`).
2. 1D `intervalIntegral` Beta density identities (`beta_int_shift`, weighted tails `D_i`, martingale property `tail_martingale`, monotonicity in threshold `L`, and exponential tail scaling `tail_exp_ratio`).
3. Recursive `Nat.rec` block observation test (`blockExp_ge_tail`, `block_test_ineq`) eliminating failure contributions at an indifference state.
4. `lemma1_step` / `lemma1_lower` (weighted tail difference), `lemma2_large_h` / `lemma2_tail` (tail control at indifference), and `lemma3_main` (coupled induction for failure sign and shortfall bound when `a + b + r ≤ 15n/14`).
5. `raw_comparison` and `weak_sign_all_masses` covering the remaining large masses (`a + b + r > 15n/14`).
6. `shortfall_mono_u` and `rare_success` completing `16 * N * (c / (c + d)) ≤ 1` for all positive real Beta prior masses, followed by `H1`, `H2`, and `theorem main`.

## Replay

Place `RareSuccess.lean` as `OMAReductions/R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1.lean` alongside the upstream files from `lefttosolve2/open-math-agents` (`statements/finance-berry-two-armed-bandit.lean`, `reductions/finance-berry-two-armed-bandit.R3.lean`, `reductions/finance-berry-two-armed-bandit.R3.H2.R1.lean`) at the pinned `OMAStatements/` and `OMAReductions/` paths, compile sequentially with Lean 4.33.1 and matching Mathlib, and audit `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R1.main` in a separate file.

Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html and Berry (1972), https://doi.org/10.1214/aoms/1177692553 .
