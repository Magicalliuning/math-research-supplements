# Cartesian products, Xu–Yang edge-connectivity theorem, hypercubes, Rook's graphs, and Hamming graphs

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 46, 29 December 2026 (UTC+8).

This formalizes the Xu–Yang (2006) edge-connectivity lower bound for Cartesian products of finite simple graphs from first principles and applies it to exclude all hypercubes `Q_d` (`d ≥ 2`), all bipartite Cartesian products, all Rook's graphs `K_a □ K_b` with `a + b ≥ 18`, and all Hamming graphs `H(d, q)` with `q ≥ 9, d ≥ 2` in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([CartesianProductBound.lean](CartesianProductBound.lean)), building on [VertexTransitiveDirac.lean](VertexTransitiveDirac.lean) and [BipartiteApex.lean](BipartiteApex.lean), proves 13 public theorems:

1. **Cartesian product degrees and bipartiteness** (`cartesianProd_degree`, `cartesianProd_bipartite`, `bipartite_cartesianProd_not_half`, `hypercubeGraph_bipartite`, `hypercube_not_half`): exact degree sum `deg(u, v) = deg_G(u) + deg_H(v)`, bipartiteness preservation, exclusion of all bipartite Cartesian products `G □ H` (`m, n ≥ 2`), and exclusion of all `d`-dimensional hypercubes `Q_d` (`d ≥ 2`).
2. **Xu–Yang edge-connectivity theorem & universal product bound** (`cartesian_edge_conn_ge`, `half_cartesian_edge_conn_bound`): proves from first principles that for any `λ_G`-edge-connected `G` of minimum degree `≥ d_G` and `λ_H`-edge-connected `H` of minimum degree `≥ d_H`, the Cartesian product `G □ H` is `min(λ_G * n, λ_H * m, d_G + d_H)`-edge-connected; consequently any half-connected `G □ H` satisfies `2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2` where `L = min(λ_G * n, λ_H * m, d_G + d_H)`.
3. **Rook's graphs `K_a □ K_b`** (`rooksGraph_edge_conn`, `half_rooksGraph_bound`, `half_rooksGraph_sum_le_17`): proves `K_a □ K_b` (`a, b ≥ 2`) is `(a + b - 2)`-edge-connected and deduces the sharp finite bound `a + b ≤ 17` for every half-connected Rook's graph.
4. **Hamming graphs `H(d, q)`** (`hammingGraph_edge_conn`, `half_hammingGraph_bound`, `hammingGraph_large_alphabet_not_half`): proves by induction via `cartesian_edge_conn_ge` that `H(d, q)` (`q ≥ 2, d ≥ 1`) is `d * (q - 1)`-edge-connected, deduces `2 ^ (d * (q - 1) + 1) ≤ (d * (q - 1) + 2) * (q ^ d) ^ 2`, and proves `¬ IsHalfConnected (hammingGraph q d)` for **every** `q ≥ 9` and `d ≥ 2`.

## Verification

Author-side clean replay of all 22 transitive modules (`Core` through `VertexTransitiveDirac`, `EdgeTransitiveAndSmallOrders`, and `CartesianProductBound`) from an empty output directory on `DESKTOP-3AICI8F` with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 13 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [edge-transitive-cartesian-verification.txt](edge-transitive-cartesian-verification.txt). No independent review or upstream merge is claimed.
