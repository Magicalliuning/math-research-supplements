# Strict reliability monotonicity and the half-connected antichain theorem

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 40, 29 December 2026 (UTC+8).

This proves strict monotonicity of all-terminal reliability along proper spanning inclusions on connected finite simple graphs and its edge-perturbation consequences for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([ReliabilityMonotonicity.lean](ReliabilityMonotonicity.lean)), depending only on [Core.lean](Core.lean), [DegenerateBound.lean](DegenerateBound.lean), and [GeneralStructure.lean](GeneralStructure.lean), proves:

1. **`connCount_add_edge_strict_gt`**: adding any non-edge `{u, v}` to a connected graph `G` strictly more than doubles the connected spanning subgraph count: `2 * connCount G < connCount (G ⊔ fromEdgeSet {s(u, v)})`, via deleting the first edge along a `u`-`v` path in a minimum-edge spanning tree of `G`.
2. **`rel_strict_mono`**: whenever `G.Connected` and `G < H`, `connCount G * 2 ^ H.edgeSet.ncard < connCount H * 2 ^ G.edgeSet.ncard`.
3. **`half_antichain`**: no two comparable graphs `G < H` on `Fin n` can both be half-connected (half-connected graphs on `Fin n` form a strict antichain in the subgraph lattice).
4. **`half_add_edge_gt_half`** and **`half_del_edge_lt_half`**: adding any non-edge to a half-connected graph strictly pushes reliability above `1/2`; deleting any edge from a half-connected graph (`n ≥ 3`) strictly pushes reliability below `1/2`.
5. **`supergraph_gt_half_not_half`** and **`subgraph_lt_half_not_half`**: reliability `> 1/2` propagates strictly upward to all supergraphs, and reliability `< 1/2` propagates strictly downward to all connected spanning subgraphs.

## Verification

Author-side clean replay (together with [BipartiteApex.lean](BipartiteApex.lean)) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, 26 checked public theorems across both modules depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [bipartite-apex-verification.txt](bipartite-apex-verification.txt). No independent review or upstream merge is claimed.
