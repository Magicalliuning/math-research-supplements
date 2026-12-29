# Uniform rare-success theorem for Berry's two-armed bandit (`8 * N * y ≤ 1`)

Liuning Peng (`@Magicalliuning`), 29 December 2026. Lean 4.33.1 formalization with Antigravity (Gemini), sharpening the `16 * N * y ≤ 1` uniform rare-success theorem (`increments/berry/rare`, [PR #402738](https://github.com/lefttosolve2/open-math-agents/pull/402738)) formalized from `@PythonProgrammer77`'s manuscript (Left to Solve parent desk note `3329362`, https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4), building on `@JasonZhu314` (`R3`, desk note `3251380`), `@TommyMaHaoKun` (`R1.H1.R1`), and `@Magicalliuning` (desk note `3320010`).

## Scope

This increment doubles the horizon-mean product range of the uniform all-mass rare-success theorem by proving, for all positive real Beta prior parameters `0 < a, 0 < b, 0 < c, 0 < d` with `a + b ≤ c + d` and `c / (c + d) ≤ a / (a + b)`, and all finite horizons `N : ℕ` (`N + 1` total pulls),

```lean
theorem rare_success_eight (N : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a + b ≤ c + d) (he : c / (c + d) ≤ a / (a + b))
    (hr : 8 * (N : ℝ) * (c / (c + d)) ≤ 1) :
    pullSecond N a b c d ≤ pullFirst N a b c d
```

with **no upper restriction on prior masses**. In particular, this unconditionally closes the entire sub-interval `1 / 16 < (k + 1) * (c / (c + d)) ≤ 1 / 8` of `H1` in [PR #402738](https://github.com/lefttosolve2/open-math-agents/pull/402738).

This is a **partial result** toward Berry (1972) Conjecture B. The remaining regime `1 / 8 < (k + 1) * (c / (c + d))` (outside other proved regimes) remains open; the full conjecture is not solved.

## Verification

- File: `RareSuccess8.lean` (`OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R2_H1_R1`, SHA256 `1973b70ee9978e1e18e2e4de087d28d15879b0f39f49afd0416dae461aa7de86`, 2903 lines)
- Toolchain: Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) + matching Mathlib
- Forbidden tokens check (`lint.py --code`): `ok: true`, `errors: []`, zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option`, or `#`-commands
- `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H1_R2_H1_R1.rare_success_eight`: `[propext, Classical.choice, Quot.sound]`
- Full clean standalone replay log (`S_finance_berry_two_armed_bandit` → `R3` → `R3_H2_R1` → `RareSuccess8` → `Check8` (exit 0 on every module; zero `sorry`/`axiom`/`set_option`)): see `verification.txt`.

Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html and Berry (1972), https://doi.org/10.1214/aoms/1177692553 .
