# Berry Run-Recursion Reduction (`R3.H2.R2.H2.R1.H2.R1`)

2026-12-30. Liuning Peng (`@Magicalliuning`), with Antigravity (Gemini).

> **Scope & Honesty Note:** This increment proves a strict five-regime reduction of `finance-berry-two-armed-bandit.R3.H2.R2.H2.R1.H2` (the rational run-recursion subproblem of merged PR `#403783` / `#400524`). Both remaining uncovered branches (`H1`: `p ≤ 1/2` and `H2`: `1/2 < p < 1`, for `6 ≤ h`, `1 < (h - 1) * (1 - p)`, `3 < (h + i + 1) * (1 - p)`) remain open, and the full Berry (1972) Conjecture B is **not** claimed solved.

## Main Result

[`RunH2R1.lean`](RunH2R1.lean) (`OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1_H2_R1.main`, SHA256 `7c60a6ef0bc7c7ffb364a8ac1a81fd6409334d38ac9c425d9424218ffb2ee756`) unconditionally proves `M ≤ L` (ruling out the hypothesis `L < M` of `R3.H2.R2.H2.R1.H2`) across five complementary regimes:

1. **`h = 3`** (all `i ≥ 1`, `p ∈ (0, 1)`, `0 < s < t`).
2. **`h = 4`** (all `i ≥ 1`, `p ∈ (0, 1)`, `0 < s < t`).
3. **`h = 5`** (all `i ≥ 1`, `p ∈ (0, 1)`, `0 < s < t`), closing the four residual crossing tuples `(k, fp, jp, gp) ∈ {(2,2,0,0), (2,3,0,0), (3,2,0,0), (2,2,1,0)}` via exact `R_2` and `R_3` rational crossing bounds.
4. **`((h : ℚ) - 1) * (1 - p) ≤ 1`** (all horizons `h ≥ 3`, all `i ≥ 1`, `0 < s < t` — unbounded `h` and `i`).
5. **`((h : ℚ) + (i : ℚ) + 1) * (1 - p) ≤ 3`** (all horizons `h ≥ 3`, `0 < s < t` — unbounded `h`).

The strict residual (`6 ≤ h`, `1 < (h - 1) * (1 - p)`, `3 < (h + i + 1) * (1 - p)`) is split at `p = 1/2` into two disjoint, non-empty hypotheses:
- `H1`: `0 < p ≤ 1 / 2`
- `H2`: `1 / 2 < p < 1`

## Method

- **`BerryRunBridge`**: Casts the rational run recursion `F : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ` to a real-valued `R`, proves coordinate monotonicity (`R_nonneg_and_mono`), and establishes exact run-value symmetry `S_symm` (`W - R` is invariant under arm swaps, inspired by `@csjune`'s `#405390`), yielding `R_le_of_pull`.
- **`RunShift`**: Proves a symmetric induction schema `run_shift_of_safe` yielding termwise monotonicity `R h A1_M A2_M ≤ R h A1_L A2_L` and `R h A2_L A1_L ≤ R h A2_M A1_M` (hence `M ≤ L`), combined with an exact coordinate-dominance vs. smaller-mass crossing dichotomy (`cross_dichotomy`) and the four exact polynomial crossing lemmas for `h ≤ 5`.

## Author Verification

- **Toolchain**: Lean `4.33.1` + Mathlib (`-DwarningAsError=true`, `lean -j1 -M8192`).
- **Dependency chain**: `OMAStatements.S_finance_berry_two_armed_bandit` → `OMAReductions.R_finance_berry_two_armed_bandit_R3` → `R3_H2_R2` → `R3_H2_R2_H2_R1` → `R3_H2_R2_H2_R1_H2_R1`.
- **Axioms** ([`verification-r1.txt`](verification-r1.txt)):
  `'OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Lint** ([`lint-r1.json`](lint-r1.json)): `ok: true`, `errors: []`, zero `sorry`/`axiom`/`set_option`.

## Credits

- `@Magicalliuning` (Liuning Peng), with Antigravity (Gemini), building on:
  - `R3.H2.R2` (`@Magicalliuning`, `#400524`),
  - `R3.H2.R2.H2.R1` (`@iKzN`, `#403783`),
  - `R3.H2.R2.H1` run-value symmetry idea (`@csjune`, `#405390`),
  - `BerryCrossing` (`@TommyMaHaoKun`, GPT 6.3 Astra, Apache-2.0, adapted in merged `#403519`).
