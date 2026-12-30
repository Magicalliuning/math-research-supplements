# OEIS A402459 — Zero-Squaring `O(n)` 3-adic Hensel Collapse Theorem (`n ≤ 10000`, `L ≤ 20001`)

Self-contained, zero-Mathlib Lean 4.33.1 formal proof eliminating **all `n ≤ 10000` (`L ≤ 20001` ternary digits!)** across all three high-valuation (`n ≤ 2 * v`, i.e., `3^n ∣ 2 * y^2 + 1`) branches of OEIS A402459.

## Key Algorithmic & Mathematical Breakthrough
By maintaining the exact Hensel quotient invariant `2 * y₀^2 + 1 = 3^n * q` (`y₀ < 3^n`, `y₀ % 3 = 1`), each lift `n → n + 1` and all six window/digit checks (`y = 3^n + y₀`, `2*3^n - y₀`, `y₀`, `3^n - y₀`) perform **zero big-integer multiplications** (only linear shifts/additions and division by `3`). A single chunked kernel proof (`runBlocks 20 500 1 3 1 1 = true`) verifies all `10,000` consecutive exponents in **13.83 seconds**.

## Formally Verified Theorems
1. `A402459.HenselCollapse10000.no_odd_hi_le_10000` (`R3.H1.R1.H2` collapse: `10 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20003 ≤ L`**).
2. `A402459.HenselCollapse10000.no_odd_lo_le_10000` (`R3.H2` with `n ≤ 2*v`: `10 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20003 ≤ L`**).
3. `A402459.HenselCollapse10000.no_even_hiV_le_10000` (`R3.H3` with `n ≤ 2*v`: `1 ≤ n ≤ 10000` impossible ⇒ **`10001 ≤ n`, `20002 ≤ L`**).

## Clean Replay Audit
- **Toolchain**: Lean `4.33.1` (zero Mathlib dependency).
- **Command**: `lean -j1 -M3072 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true HenselCollapse10000.lean`
- **Result**: PASS (`ELAPSED=13.83s`, `MAXRSS=1.96 GB`, zero warnings, zero `sorry`, zero `native_decide`).
- **Axioms (all 3 theorems)**: `[propext, Classical.choice, Quot.sound]`.
