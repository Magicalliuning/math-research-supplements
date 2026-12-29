# Bipartite parity dichotomy, unconditional average-degree order bounds, and apex mod-4 obstructions

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 40, 29 December 2026 (UTC+8).

This establishes three families of verified obstructions for [Philip Weiss's problem](https://mathoverflow.net/questions/516850): complete classification of bipartite half-connected graphs, unconditional global order upper bounds from average degree alone, and a universal apex mod-4 congruence resolving all complete tripartite graphs `K_{1,b,c}`. **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([BipartiteApex.lean](BipartiteApex.lean)), building on [ChromaticJoin.lean](ChromaticJoin.lean) and [GeneralStructure.lean](GeneralStructure.lean), proves:

1. **Bipartite parity & uniqueness of `K_2`**:
   - `bipartite_connCount_odd`: every connected bipartite graph on `n ≥ 1` vertices has an odd number of connected spanning subgraphs.
   - `bipartite_not_half` and `half_connected_bipartite_order_eq_two`: no bipartite graph on `n ≥ 3` vertices is half-connected; the sole half-connected bipartite graph is `K_2`.
   - `pow2_sub_two_join_bipartite_not_half` and `k2_join_bipartite_not_half`: `K_{2^s - 2} ∨ B` is never half-connected for any `s ≥ 2` and any connected bipartite graph `B` on `m ≥ 2` vertices.
2. **Unconditional average-degree and edge-density order bounds** (no degeneracy or colorability hypothesis):
   - `avg_degree_order_bound`: if `2 * |E(G)| ≤ d * n` and `IsHalfConnected G`, then `n < (d + 1) ^ 2 * 2 ^ d`.
   - `edge_density_order_bound`: if `|E(G)| ≤ c * n` and `IsHalfConnected G`, then `n < (2 * c + 1) ^ 2 * 2 ^ (2 * c)`.
   - Sharp low-average-degree corollaries: `avg_deg_le_two_order_le_three` (`n ≤ 3` for `2|E| ≤ 2n`), `avg_deg_le_three_order_le` (`n ≤ 80` for `2|E| ≤ 3n`), and `avg_deg_le_four_order_le` (`n ≤ 250` for `2|E| ≤ 4n`).
3. **Universal apex mod-4 formula and complete tripartite `K_{1,b,c}`**:
   - `apex_connCount_eq` and `apex_connCount_mod_four`: exact component-product formula for `K_1 ∨ H` and its universal congruence modulo `4`,
     `C(K_1 ∨ H) ≡ 2^|E(H)| - 2 * ∑_{|S| ≥ 2} connCount(H[S]) * 2^|E(H[Sᶜ])| [ZMOD 4]`.
   - `apex_bipartite_v2_one_not_half`: whenever `H` is bipartite with `|E(H)| ≥ 2` and an odd number of subsets `S` (`|S| ≥ 2`) have `H[S]` connected and `Sᶜ` independent, `v_2(C(K_1 ∨ H)) = 1` and `¬ IsHalfConnected (K_1 ∨ H)`.
   - `complete_tripartite_one_v2` and `complete_tripartite_one_not_half`: for all `b ≥ 1` and `c ≥ 2`, `v_2(C(K_{1,b,c})) = 1` and `¬ IsHalfConnected K_{1,b,c}`.

## Verification

Author-side clean replay of all 18 transitive modules (together with [ReliabilityMonotonicity.lean](ReliabilityMonotonicity.lean)) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, 26 checked public theorems across both modules depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [bipartite-apex-verification.txt](bipartite-apex-verification.txt). No independent review or upstream merge is claimed.
