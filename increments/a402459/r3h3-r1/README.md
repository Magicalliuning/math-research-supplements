# `oeis-a402459.R3.H3.R1` — Reduction of the Positive-Carry Even-Length Branch (`R3.H3`)

- **Target**: `OMA.R_oeis_a402459_R3.H3` (unclaimed third child of `R3`).
- **Verification**: Lean `4.33.1` + Mathlib, CI-exact strict flags (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), statement guard + `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms (`ELAPSED=396.72s`, `MAXRSS=7.08 GB`).
- **Main Results**:
  - Exact mod-27 lock `u % 27 ∈ {7, 11, 16, 20}` and `b % 9 = 4`.
  - Complete 16-root depth-8 kernel elimination of all `n ≤ 15`, pushing `16 ≤ n` (`L = 2*n ≥ 32`).
  - Repunit factorization window and coprime product divisor split `d = p * q` with `p ∣ 3^n - 1`, `q ∣ 3^n + 1`, and balanced bounds `p^2, q^2 < 2*T*u`, `T < 24*p^2*u, 24*q^2*u`.
  - Odd-power suffix lower bound `3^(2*j+1) ≤ ((2*u - 1) % 3^(2*j+1) + 1)^2 + 2`.
  - Parity split into `H1` (`n = 2*k ≥ 16`, `8 ∣ d * e`) and `H2` (`n = 2*k + 1 ≥ 17`, `4 ∣ d * e`).
