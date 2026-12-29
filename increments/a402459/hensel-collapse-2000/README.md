# OEIS A402459 — 3-adic Hensel Collapse Theorem (`n ≤ 2000`, `L ≤ 4001`)

Self-contained, zero-Mathlib Lean 4.33.1 formal proof eliminating **all `n ≤ 2000` (`L ≤ 4001`)** across every high-valuation (`n ≤ 2 * v`, i.e., `3^n ∣ 2 * y^2 + 1`) regime of OEIS A402459.

## Key Mathematical Insight
Whenever `2 * y^2 + 1 = 2 * x^2 + 3^L` with `3^v ∣ x` and `n ≤ 2 * v`:
- `3^n ∣ 2 * y^2 + 1` locks `y % 3^n` uniquely into `{y₀(n), 3^n - y₀(n)}`, where `y₀(n) = √(-1/2) mod 3^n` (`y₀(n) % 3 = 1`) is the unique 3-adic Hensel root.
- This collapses the exponential `O(3^n)` 3-adic lifting tree into `O(1)` candidates per length `n`.
- Checking the bottom 24 ternary digits (4 × 6-trit verified lookup mask `mask729`) of `x^2 / 3^n` eliminates 100% of candidates up to `n = 2000` (`L = 4001`) in a single 5.64-second `decide +kernel` call.

## Formally Verified Theorems
1. `A402459.HenselCollapse.no_odd_hi_le_2000` (`R3.H1.R1.H2` collapse: `10 ≤ n ≤ 2000` impossible ⇒ **`2001 ≤ n`, `4003 ≤ L`**).
2. `A402459.HenselCollapse.no_odd_lo_le_2000` (`R3.H2` with `n ≤ 2*v`: `10 ≤ n ≤ 2000` impossible ⇒ **`2001 ≤ n`, `4003 ≤ L`**).
3. `A402459.HenselCollapse.no_even_hiV_le_2000` (`R3.H3` with `n ≤ 2*v`: `1 ≤ n ≤ 2000` impossible ⇒ **`2001 ≤ n`, `4002 ≤ L`**).

## Clean Replay Audit
- **Toolchain**: Lean `4.33.1` (zero Mathlib dependency).
- **Command**: `lean -j1 -M2048 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true HenselCollapse2000.lean`
- **Result**: PASS (`ELAPSED=5.64s`, `MAXRSS=892 MB`, zero warnings, zero `sorry`, zero `native_decide`).
- **Axioms (all 3 theorems)**: `[propext, Classical.choice, Quot.sound]`.
