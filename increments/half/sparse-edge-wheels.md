# Sharp edge-count lower bound (`|E| ≥ 2n − 2`), `2`-degenerate/subcubic/fan/prism/Möbius classifications, `3`-core theorem, and all wheels `W_k`

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 51, 30 December 2026 (UTC+8).

This establishes the sharp universal edge-count lower bound `|E(G)| ≥ 2n − 2` for every half-connected graph of order `n ≥ 4`, collapses earlier finite upper bounds for `2`-degenerate, average-degree-`≤ 3`, and subcubic graphs to exact `K_2`/`K_3` classifications, proves a universal `3`-core structure theorem, and excludes all fans, prisms, Möbius ladders, and wheel graphs `W_k` (`k ≥ 3`) in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([SparseEdgeAndWheels.lean](SparseEdgeAndWheels.lean)), building on [EdgeTransitiveAndSmallOrders.lean](EdgeTransitiveAndSmallOrders.lean) and [CartesianProductBound.lean](CartesianProductBound.lean), proves 19 public theorems:

1. **Universal sharp edge-count lower bound** (`connected_edge_card_ge`, `edge_le_2n_sub_3_rel_lt_half`, `half_edge_card_ge_two_n_sub_two`):
   - Every connected spanning subgraph of a graph on `n ≥ 1` vertices has `≥ n − 1` edges.
   - Via the edge-complement involution on spanning subgraphs, **every** graph `G : SimpleGraph (Fin n)` with `n ≥ 4` and `|E(G)| ≤ 2n − 3` satisfies `2 * connectingCount G < 2 ^ |E(G)|` (strictly below `1/2`, sharp because `n = 7, m = 13` vs `2n − 2 = 12`).
   - Consequently every half-connected graph on `n ≥ 4` vertices has `|E(G)| ≥ 2n − 2`.
2. **Exact classifications (`K_2` and `K_3` only)** (`two_degenerate_edge_le`, `two_degenerate_rel_lt_half`, `two_degenerate_half_iff`, `avg_deg_le_three_half_iff`, `max_deg_le_three_half_iff`):
   - Collapses the earlier bounds (`n < 240`, `n ≤ 80`, `n < 32`) to exact equality: every `2`-degenerate graph (including all outerplanar, series-parallel, and `2`-tree graphs), every graph with `2|E| ≤ 3n` (average degree `≤ 3`), and every subcubic graph (`Δ ≤ 3`, including all cubic graphs and Generalized Petersen graphs) is half-connected if and only if `n = 2` (`K_2`) or `n = 3` (`K_3`).
3. **Classic sparse families** (`fanGraph_rel_lt_half`, `fanGraph_half_iff`, `prismGraph_rel_lt_half`, `prismGraph_not_half`, `mobiusLadder_rel_lt_half`, `mobiusLadder_not_half`):
   - Every fan `F_k = K_1 ∨ P_k` (`k ≥ 1`) is half-connected iff `k = 1` (`K_2`) or `k = 2` (`K_3`).
   - Every prism `C_k □ K_2` (`k ≥ 3`) and every Möbius ladder `M_{2k}` (`k ≥ 3`) has reliability strictly `< 1/2` and is never half-connected.
4. **Universal `3`-core structure theorem** (`ge_half_del_deg_le_two_gt_half`, `half_has_three_core`):
   - Deleting a vertex of degree `≤ 2` from any graph on `n ≥ 4` vertices with reliability `≥ 1/2` strictly increases reliability above `1/2`.
   - Every half-connected graph `G` of order `n ≥ 4` contains an induced `3`-core `S` (`4 ≤ |S|`) with minimum degree `δ(G[S]) ≥ 3`, edge count `|E(G[S])| ≥ 2|S| − 2`, and `2 ^ |E(G[S])| ≤ 2 * connCount (G[S])`.
5. **All wheels `W_k = K_1 ∨ C_k` (`k ≥ 3`)** (`cycleGraph_connCount`, `wheelGraph_v2_one`, `wheelGraph_not_half`):
   - Proves `connectingCount (C_k) = k + 1`, then applies `apex_connCount_mod_four` to show `v_2(connectingCount (W_k)) = 1` (`2 ∣ C(W_k)` and `¬ 4 ∣ C(W_k)`) for every `k ≥ 3`, excluding all wheels unconditionally.

## Verification

Author-side clean replay from an empty output directory on `DESKTOP-3AICI8F` (`windows`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 19 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]`, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [round50-verification.txt](round50-verification.txt). No independent review or upstream merge is claimed.
