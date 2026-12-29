# Mader's edge-connectivity theorem, vertex-transitive degree sandwich, and Ore/Dirac obstructions

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 44, 29 December 2026 (UTC+8).

This proves Mader's theorem (`λ(G) = d` for connected vertex-transitive graphs) from first principles via cut submodularity and combines it with Karger's logarithmic edge-connectivity bound ([EdgeConnectivityBound.lean](EdgeConnectivityBound.lean)) and the maximum-degree lower bound ([DegenerateBound.lean](DegenerateBound.lean)) to sandwich **every** vertex-transitive (e.g., Cayley and circulant) half-connected graph into a tight logarithmic degree window and exclude all large Ore/Dirac and half-density diameter-`≤ 2` graphs for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([VertexTransitiveDirac.lean](VertexTransitiveDirac.lean)), depending only on [Core.lean](Core.lean), [DegenerateBound.lean](DegenerateBound.lean), [GeneralStructure.lean](GeneralStructure.lean), and [EdgeConnectivityBound.lean](EdgeConnectivityBound.lean), proves:

1. **`cutEdges_submodular`**: exact submodularity of the edge-cut function on `Finset (Fin n)`:
   `(cutEdges G (A ∩ B)).ncard + (cutEdges G (A ∪ B)).ncard ≤ (cutEdges G A).ncard + (cutEdges G B).ncard`.
2. **`vertexTransitive_edge_conn_eq_deg`** (Mader's theorem, 1971): every connected vertex-transitive graph `G : SimpleGraph (Fin n)` (`n ≥ 2`) of regularity degree `d` is `d`-edge-connected (`IsEdgeConnected G d`), proved cleanly via minimum-cardinality minimum-cut atoms (`φ(A) = A` or `Disjoint A (φ(A))`), uniform out-degree `k_out ≥ 1`, and `d ≤ (a - 1) + k_out ≤ a * k_out = λ`.
3. **`vertexTransitive_high_deg_not_half`** and **`half_vertexTransitive_deg_sandwich`**: **every** vertex-transitive half-connected graph of order `n ≥ 2` and regularity degree `d = G.degree v` satisfies the double-logarithmic sandwich
   `n < (d + 1) * 2 ^ d`  and  `2 ^ (d + 1) ≤ (d + 2) * n ^ 2`
   (asymptotically `log₂ n - log₂ log₂ n ≤ d ≤ 2 log₂ n + log₂ log₂ n + 1`).
4. **`ore_diam_two`** and **`half_ore_min_deg_bound`**: every graph satisfying Ore's condition (`∀ u ≠ v, ¬ G.Adj u v → n ≤ G.degree u + G.degree v`) has diameter `≤ 2` and hence `λ(G) = δ(G)`; consequently every half-connected Ore graph has a vertex `v` with `2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`.
5. **`dirac_gt_half_of_order_ge_23`** and **`half_dirac_order_le_22`**: every Dirac graph (`∀ v, n ≤ 2 * G.degree v`, i.e., `δ(G) ≥ ⌈n / 2⌉`) of order `n ≥ 23` has reliability strictly above `1/2` and is never half-connected; every half-connected Dirac graph has order `n ≤ 22` (sharpening [MinDegreeBound.lean](MinDegreeBound.lean)'s `δ ≥ (n + 4) / 2` threshold for all `n ≥ 23`).
6. **`regular_diam_two_sandwich`** and **`half_density_diam_two_order_le_25`**: every `d`-regular diameter-`≤ 2` half-connected graph (covering all connected strongly regular, Moore, and Paley graphs) obeys `n < (d + 1) * 2 ^ d ∧ 2 ^ (d + 1) ≤ (d + 2) * n ^ 2`, and if `∀ v, n ≤ 2 * G.degree v + 1` then `n ≤ 25`.

## Verification

Author-side clean replay of all 5 transitive modules (`Core`, `DegenerateBound`, `GeneralStructure`, `EdgeConnectivityBound`, `VertexTransitiveDirac`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [vertex-transitive-dirac-verification.txt](vertex-transitive-dirac-verification.txt). No independent review or upstream merge is claimed.
