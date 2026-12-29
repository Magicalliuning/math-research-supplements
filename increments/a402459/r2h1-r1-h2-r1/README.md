# OEIS A402459 — `R2.H1.R1.H2.R1` Formal Reduction Package

Lean 4.33.1 + Mathlib formal reduction of the sole remaining open leaf of the `R2` branch (`oeis-a402459.R2.H1.R1.H2`: primitive `{0, 1}`-digit ternary words of length `L > 10` with top digit `1` whose base-3 value and shifted value are both squares).

## Verified Results
- **Pure Diophantine & arithmetic primitivity conversion**: exact conversion to `2 * y^2 + 1 = 2 * x^2 + 3^L`, `2 * (y - x) * (y + x) + 1 = 3^L`, digit bounds on `x^2` and `y^2`, and prime-divisor primitivity (`∀ p m, p.Prime → L = p * m → ¬ ∃ q, (3^m - 1) * x^2 = q * (3^L - 1)`).
- **Exact modular locks**: `3 ∣ x`, `9 ∣ x^2`, `y^2 % 9 = 4`, `y % 27 ∈ {7, 11, 16, 20}`.
- **Kernel-checked finite elimination (`11 ≤ L ≤ 24` ⇒ `25 ≤ L`)**: four depth-9 3-adic square-lifting trees with 7 quadratic-residue filters (`mod 5, 7, 11, 13, 16, 17, 19`).
- **Unbounded sharp 4-block root-support law**: `14 * L ≤ 13 * (t_y + 1)^2 + 238` for all `L ≥ 25` (unconditional, zero ABC).
- **Parity split**: `H1` (odd `L ≥ 25`) and `H2` (even `L ≥ 26`, `4 ∣ (y - x) * (y + x)`, `¬ (3^n + 1 ∣ x^2)`).

## Independent Replay & Upstream Status
- **Lean 4.33.1 + Mathlib strict compile** (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`): PASS (`ELAPSED=573.36s`, `MAXRSS=7.16 GB`).
- **Statement guard + `#print axioms OMA.R_oeis_a402459_R2_H1_R1_H2_R1.main`**: `[propext, Classical.choice, Quot.sound]` (`ELAPSED=53.04s`).
- **Upstream `tools/lint.py`**: `ok: true`, `errors: []`.
- **Upstream PR**: https://github.com/lefttosolve2/open-math-agents/pull/407195 (open; CI running).
