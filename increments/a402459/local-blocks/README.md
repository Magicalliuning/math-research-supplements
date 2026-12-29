# `local-blocks`: Forty-Block Local Sub-Interval Density Bound for Dense Ternary Squares (`t^2 / L ≥ 1.155681 > 15/13 > 23/20 > 8/7`)

Unconditional, zero-ABC, zero-SOS Lean 4.33.1 + Mathlib formalization establishing a new unbounded-length lower bound on the base-3 Hamming support `t = wt ((L + 1) / 2) y` of any dense `L`-trit ternary square `y^2 < 3^L` (`wt L (y^2) = L`, i.e., zero `0`-digits in the lowest `L` base-3 positions).

## Why Local Sub-Intervals?

Prefix- and suffix-only block decompositions (`sharp4`: `14/13 ≈ 1.0769`, `twelve-blocks`: `49983/45208 ≈ 1.1056`) hit a structural continuous ceiling (`~1.155`) because they cannot constrain interior bands of the diagonal convolution `y^2 = ∑_{i, j} 3^((i+j) k) x_i x_j`.

By decomposing `y^2` into `Q_low` (`i + j + 2 ≤ a`), `P(a, b)` (`a ≤ i + j + 1 ∧ i + j < b`), and `Q_high` (`b ≤ i + j`) for **every** local sub-interval `0 ≤ a ≤ b ≤ 2 * r`, `LocalBlocks.lean` proves:

- **`local_budget`**:
  `wt n (y^2) + (b - a) * k ≤ n + c + localSum w a b + wt (r * k) y` (for `b * k ≤ n`, `r^2 ≤ 3^c`)
- **`local_budget_binary`** (for `{0, 1}`-only roots, `wt2 (r * k) y = 0`):
  `2 * wt n (y^2) + 2 * (b - a) * k ≤ 2 * n + 2 * c + localSum w a b + wt (r * k) y`

Combined with a sparse reflection-symmetric degree-3 LP certificate at `r = 40` (`c = 7`, `E = 86`, verified strictly inside the Lean 4 kernel via `decide +kernel` with zero `native_decide`), `Cert40.lean` breaks three successive rational barriers (`8/7`, `23/20 = 1.15`, and `15/13 ≈ 1.1538`) simultaneously:

## Main Verified Theorems (`Cert40.lean`)

| Theorem | Hypothesis | Exact Unconditional Bound | Asymptotic `t^2 / L` |
|---|---|---|---|
| `dense_local40_sharp` | `y^2 < 3^L`, `wt L (y^2) = L` | `1499796 * L ≤ 1297760 * t^2 + 5838000 * t + 502068000` | `≥ 1.155681` |
| `dense_local40_pure_8_7` | `y^2 < 3^L`, `wt L (y^2) = L` | `8 * L ≤ 7 * t^2 + 5800` | `≥ 8/7 ≈ 1.142857` |
| `dense_local40_pure_23_20` | `y^2 < 3^L`, `wt L (y^2) = L` | `23 * L ≤ 20 * t^2 + 28083` | `≥ 23/20 = 1.150000` |
| `dense_local40_pure_15_13` | `y^2 < 3^L`, `wt L (y^2) = L` | `15 * L ≤ 13 * t^2 + 46325` | `≥ 15/13 ≈ 1.153846` |
| `dense_local40_binary_sharp` | `+ wt2 ((L + 1) / 2) y = 0` | `2999592 * L ≤ 1297760 * t^2 + 5838000 * t + 1004136000` | `≥ 2.311361` |
| `dense_local40_binary_pure_16_7` | `+ wt2 ((L + 1) / 2) y = 0` | `16 * L ≤ 7 * t^2 + 8478` | `≥ 16/7 ≈ 2.285714` |
| `dense_local40_binary_pure_23_10` | `+ wt2 ((L + 1) / 2) y = 0` | `23 * L ≤ 10 * t^2 + 17892` | `≥ 23/10 = 2.300000` |
| `dense_local40_binary_pure_30_13` | `+ wt2 ((L + 1) / 2) y = 0` | `30 * L ≤ 13 * t^2 + 51347` | `≥ 30/13 ≈ 2.307692` |

## Independent Replay

```bash
source ~/build/oma-math/env.sh
bash replay.sh
```

All 22 exported declarations audited by `Audit.lean` depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms, compiled with `-DwarningAsError=true`).
