# Exact 2-adic valuation obstructions beyond the near-half family

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 32, 29 December 2026 (UTC+8).

This turns back to the exact equality `2 C(G) = 2^|E(G)|` (i.e. `v_2(C(G)) = |E(G)| - 1`) for [Weiss's problem](https://mathoverflow.net/questions/516850), following the obstruction in [obstruction.md](obstruction.md) showing that low-bit congruences modulo `2^(p+2)`, sublist proximity, high minimum degree, global edge-connectivity, and fault tolerance alone cannot rule out unbounded order. **The full unbounded-order conjecture remains open.**

## What is proved

Three new Lean 4.33.1 modules prove exact 2-adic obstructions in three settings:

### 1. Exact natural-partition valuation and residual constraint in the tripartite probe family ([ExactValuation.lean](ExactValuation.lean))

Extending [ValuationGap.lean](ValuationGap.lean), [MissingHalf.lean](MissingHalf.lean), and [PanelReduction.lean](PanelReduction.lean), define for every neighborhood `S` of size `≥ 3` across the 3 parts of `K_{b,b,b}`:

    fanVal c S = |S| − 1   if Exceptional c S,
                 1         if ¬Exceptional c S and 2 ∣ W c S,
                 0         otherwise,
    natVal c U = 1 + ∑ i, fanVal c (U i).

For `2K ≤ b`, odd-weight fixed fans `T`, and `U : Fans n k` with all `|U i| ≥ 3`:

- `exact_valuation`: whenever `natVal c U < 2K`, the connected count satisfies `v_2(C(G)) = natVal c U` **exactly** (`2^(natVal c U) ∣ C` and `¬2^(natVal c U + 1) ∣ C`).
- `not_half_of_natVal_lt` and `half_natVal_ge`: `IsHalfConnected (assembled K c f T U)` forces `2K ≤ natVal c U`.
- `half_exc_excess_ge`: consequently `2K ≤ 1 + k + ∑_{i : Exceptional c (U i)} (|U i| − 2)`. This strictly strengthens `MissingHalf.need_exception`, excluding mixed configurations even when exceptional neighborhoods are present; in particular `single_small_impossible` rules out `k = 1` whenever `|U 0| < 2K`.
- `residual_dvd_two_pow` and `panel_residual_boundary`: in the exact `PanelReduction` decomposition `C = 2 z^K M(p₀) + 2^K · residual`, `2^K ∣ residual` always holds, and if an exact half-connected graph hits the boundary `natVal c U = 2K`, then `2^K ∣ residual` and `¬2^(K+1) ∣ residual` (`v_2(residual) = K` exactly).

### 2. Universal non-half-connectedness of odd-colorable joins ([JoinObstruction.lean](JoinObstruction.lean))

For any finite simple graph `H` on `Fin r` and `k ≥ 1`, let `joinInd H k = Stars.attach H (fun _ : Fin k => univ)` denote the graph join `H ∨ I_k` with an independent set of size `k`.

- `properCount_join`: whenever `AtLeast H a` (no proper `(a − 1)`-coloring) and `k > 0`, `AtLeast (joinInd H k) (a + 1)` and `properCount (joinInd H k) (a + 1) = properCount H a` (exact, independent of `k`).
- `odd_join_not_half`: combining this with [FirstBit.lean](FirstBit.lean) (`more_bit`), whenever `a + 1 = 2^s` (`s > 0`), `k > 0`, `AtLeast H a`, `Odd (properCount H a)`, and `cost a + 2 ≤ |E(H)| + k r`, we have `¬IsHalfConnected (joinInd H k)`.
- `complete_odd_pow2_join_not_half`: for every `s ≥ 2` and every `k ≥ 1`, `¬IsHalfConnected (K_{2^s − 1} ∨ I_k)`.
- `odd_cycle_join_not_half`: for every `t ≥ 1` and every `k ≥ 1`, `¬IsHalfConnected (C_{2t+1} ∨ I_k)` (proved via the path-coloring recurrence `pathSame`/`pathDiff`, establishing `Odd (properCount C_{2t+1} 3)`).

### 3. Complete split graphs `K_{2^s} ∨ I_k` for all `s ≥ 2` and all `k : ℕ` ([SplitClique.lean](SplitClique.lean))

- `cost_add_bitSum` proves Legendre's identity `v_2(n!) + s_2(n) = n`; `ordCount_mul_prod` and `shapeCount_mul_denom` prove the exact set-partition shape multiplicity formula `shapeCount r λ · (∏_{x ∈ λ} x!) · (∏_t (count t λ)!) = r!`.
- `unique_pow2_shape`: for `r = 2^s` (`s ≥ 2`), among all odd-block integer partitions `λ` of `r`, the shape `(2, 1^{2^s − 2})` uniquely achieves `v_2 = 2^s − 1`, while every other odd-block shape has `v_2 ≥ 2^s`.
- `split_pow2_v2`: for all `s ≥ 2` and `k ≥ 2^s`, `v_2(C(K_{2^s} ∨ I_k)) = 2^s − 1` **exactly** (even though `K_{2^s} ∨ I_k` can get arbitrarily close to reliability `1/2`, e.g. `K_4 ∨ I_{11}` has `rel ≈ 0.4914` and `K_8 ∨ I_{177}` has `rel ≈ 0.5002`, matching the exact valuation `v_2 = 3, 7`).
- `clique_conn_three_fourths` and `split_conn_gt_half`: for `r ≥ 7` and `k < r`, an elementary cut union bound gives `3 · 2^|E(K_r)| ≤ 4 · C(K_r)` and `9 · 2^|E(K_r ∨ I_k)| ≤ 16 · C(K_r ∨ I_k)`, hence `¬IsHalfConnected (K_r ∨ I_k)`.
- `k4_count`: exact 5-term formula `C(K_4 ∨ I_k) = −6·4^k + 24·5^k − 12·6^k − 32·8^k + 64·15^k` from `StarFormula` and `shapeCount_mul_denom`.
- `split_pow2_not_half`: combining the three regimes yields `¬IsHalfConnected (K_{2^s} ∨ I_k)` for **all** `s ≥ 2` and **all** `k : ℕ` (including `k = 0`, i.e. `K_{2^s}`).

## Limitations and scope

These results exclude specific infinite families (complete split graphs with clique sizes `2^s` and `2^s − 1`, odd-cycle joins, and small-valuation configurations in the tripartite probe family) using the exact 2-adic valuation of `connectingCount G`. They do **not** exclude arbitrary graphs, nor complete split graphs `K_r ∨ I_k` with `r ∉ {2^s, 2^s − 1}` (where multiple odd-block shapes tie at the minimum 2-adic coefficient valuation), nor do they resolve `R1.H2` or `R2.H2`.

## Verification

Author-side clean replay of all 37 modules (34 prerequisites + `ExactValuation`, `JoinObstruction`, `SplitClique`) from an empty output directory on VM-203 with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]`; see [exact-2adic-verification.txt](exact-2adic-verification.txt). Note that during this run a separate concurrent process on VM-203 modified `~/build/oma-math/mathlib/.lake/packages/*`; our isolated build extracted the 379 non-Mathlib package archives cleanly from `~/build/oma-math/ltar/` into a temporary directory using `leantar` without modifying `~/build/oma-math/mathlib`. No independent review or upstream merge is claimed.
