# `oeis-a402459.R3.H1.R1.H1.R1` — Unbounded Reduction for `2*v < n` Odd-Length Zero-Remainder Branch

- **Target**: `OMA.R_oeis_a402459_R3_H1_R1.H1` (left child of merged PR `#403869`).
- **Verification**: Lean `4.33.1` + Mathlib, CI-exact strict flags (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), statement guard + `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms (`ELAPSED=705.19s`, `MAXRSS=7.16 GB`).
- **Main Results**:
  - Universal mod-24 quadratic-reciprocity prime obstruction (`∀ p, p.Prime → p ∣ M → p % 24 ∈ {1, 11}`).
  - Exact 2-adic conservation law (`v % 2 = 0 ↔ u0 % 4 = 3`) and mod-16/24 locks on `M`.
  - Conditional mod-9 (`v ≥ 2`) and mod-27 (`v ≥ 3`) residue locks on `u0`.
  - Unbounded sharp 4-block root-support law `14 * (2*n + 1) ≤ 13 * (t_y + 1)^2 + 238`.
  - Exact parity split of `v` into `H1` (`v = 2*j`, `u0 % 4 = 3`, `M % 16 = 3`) and `H2` (`v = 2*j + 1`, `u0 % 4 = 1`, `M % 16 = 11`).
