# Berry Two-Armed Bandit — `R3.H2.R1.H2.R2.H2.R1` (Shifted Power-Law Run-Score Budget)

- **Target**: `finance-berry-two-armed-bandit.R3.H2.R1.H2.R2.H2` (`p > 1/2`, `5 <= k`, `3 < (k+1)*(1-p)`).
- **Reduction file**: `PowerH2R1.lean` (738 lines, SHA256 `6ad2ab706011e0395f6d137039e5591556c909ed15ad80e8ab6ccad4230d2dc3`).
- **Mathematical result**: Proves the **Shifted Power-Law Run-Score Budget Theorem** (`BerryPowerBudget.power_budget`):
  for all horizons `k >= 2` and all positive real equal-mean Beta priors `(a, b), (c, d)` with `a + b < c + d`,
  if `(a + b) * (c + 1) <= c * (a + 1) * ((a + 1) / (a + k - 1)) ^ b`, then `pullSecond (k + 1) a b c d <= pullFirst (k + 1) a b c d`.
  This unconditionally closes roughly half of the remaining `R3.H2.R1.H2.R2.H2` parameter space across all finite horizons (including arbitrarily large `k`, arbitrarily large `k*(a+b)`, and first-arm masses `a + b > 1`), and splits the strict residual at `p = 3/4` (`c <= 3 * d` vs `3 * d < c`).
- **Verification**:
  - Lean 4.33.1 + Mathlib strict compile (`-DwarningAsError=true`, `670.41s`, `7.00 GB` RSS; audit `193.58s`).
  - `#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R2_H2_R1.main` = `[propext, Classical.choice, Quot.sound]`.
  - Zero `sorry`, zero custom axioms, zero `set_option`; upstream `tools/lint.py` and `tools/lint.py --code` both `ok: true, errors: []`.
  - Full Berry Conjecture B remains open (`H1` and `H2` remain open).
