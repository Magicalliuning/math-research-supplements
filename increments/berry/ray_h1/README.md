# Berry Rational-Ray End Regions Proof (`R1.H1.R2.H1`)

2026-12-30. Liuning Peng (`@Magicalliuning`), with OpenAI Codex and Antigravity (Gemini).

> **Scope & Honesty Note:** This file (`OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.H1`) unconditionally proves the end-regions subproblem `finance-berry-two-armed-bandit.R1.H1.R2.H1` of merged PR `#401267` (`R1.H1.R2`). The sibling midpoint-step branch `R1.H1.R2.H2` remains open, and the full Berry (1972) Conjecture B is **not** claimed solved.

## Main Result

[`RayH1Proof.lean`](RayH1Proof.lean) (`OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.H1`, SHA256 `56643a2ca6e2f00563e48746b9188ac2cf3f2128243ac5d732afbc58ca54d3f3`) discharges all three end-region cases of `R1.H1.R2.H1` for arbitrary `n : ℕ`, `0 < p < 1`, `1 ≤ r`, `0 < s`:

1. **Equal-concentration endpoint (`r = 1`)**: immediate by symmetry (`BerryRayRange.equal_actions`).
2. **Small first-arm concentration (`2 * n * s ≤ 1`)**: proved unconditionally for all `p ∈ (0, 1)` and all `r ≥ 1` via `BerryRuns.half_mass` (combining the small-separation regime with the convex-value / run-budget inequality `BerryRuns.budget_gap`).
3. **Large concentration gap (`n ≤ (r - 1) * s + 4`)**: proved unconditionally for all `p ∈ (0, 1)` via `BerryRayRange.finite_range` (from merged `R3`).

## Author Verification

- **Toolchain**: Lean `4.33.1` + Mathlib (`-DwarningAsError=true`, `lean -j1 -M8192`).
- **Clean standalone dependency chain**: `OMAStatements.S_finance_berry_two_armed_bandit` → `OMAReductions.R_finance_berry_two_armed_bandit_R1` → `OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R2` → `P_finance_berry_two_armed_bandit_R1_H1_R2_H1`.
- **Axioms** ([`verification.txt`](verification.txt)):
  `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Lint** ([`lint.json`](lint.json)): `ok: true`, `errors: []`, zero `sorry`/`axiom`/`set_option`.

## Credits

- `@Magicalliuning` (Liuning Peng), with OpenAI Codex and Antigravity (Gemini), adapting `finite_range` from `@JasonZhu314` (`R3`) and exchange/swap/monotonicity lemmas from `@TommyMaHaoKun` (`R1.H1.R1`).
