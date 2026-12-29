# Universal logarithmic edge-connectivity, diameter-2 degree, and vertex-cut bounds

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 41, 29 December 2026 (UTC+8).

This establishes universal logarithmic upper bounds on edge-connectivity, diameter-`≤ 2` minimum degree, and vertex-cut size for **every** half-connected finite simple graph `2 C(G) = 2^|E(G)|` in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([EdgeConnectivityBound.lean](EdgeConnectivityBound.lean)), depending only on [Core.lean](Core.lean), [DegenerateBound.lean](DegenerateBound.lean), and [GeneralStructure.lean](GeneralStructure.lean) (with pure `ℕ`/`ℚ` algebra — no real analysis or external probability libraries), proves:

1. **`karger_cut_count_pow`** (Karger's sharp contraction cut-counting theorem from first principles): for every `n ≥ 2`, `lam ≥ 1`, `lam`-edge-connected graph `G : SimpleGraph (Fin n)`, and `c ≥ lam`, the number `N(c) = cutCountLe G hn c` of canonical nontrivial cuts of size `≤ c` satisfies
   `2 ^ lam * N(c) ^ lam ≤ n ^ (2 * c)` (equivalently `N(c) ≤ (1/2) * n ^ (2c / lam)`).
   The proof represents contraction states directly as `Finset (Finset (Fin n))` set partitions, bounds survival by double-counting live edges across partition blocks, and proves the fractional-exponent telescoping lower bound via a pure `ℕ` log-concavity weighted AM-GM inequality.
2. **`edge_conn_disconn_bound`**: whenever `2 ≤ n`, `1 ≤ lam`, `IsEdgeConnected G lam`, and `n ^ 2 < 2 ^ lam`, summation by parts over exact cut sizes combined with Bernoulli's inequality for `r = 1 - (2^lam - n^2) / (lam * 2^lam) ∈ [1/2, 1)` gives
   `4 * (2 ^ lam - n ^ 2) * (2 ^ |E(G)| - connectingCount G) ≤ lam * n ^ 2 * 2 ^ |E(G)|`.
3. **`edge_conn_gt_half`**: whenever `2 ≤ n`, `IsEdgeConnected G lam`, and `(lam + 2) * n ^ 2 < 2 ^ (lam + 1)`, reliability is strictly above `1/2` (`2 ^ |E(G)| < 2 * connectingCount G`) and `¬ IsHalfConnected G`.
4. **`half_edge_conn_bound`**: **every** half-connected graph `G : SimpleGraph (Fin n)` has a nontrivial edge cut `A` (`A.Nonempty ∧ A ≠ univ`) of size `k = (cutEdges G A).ncard` satisfying
   `2 ^ (k + 1) ≤ (k + 2) * n ^ 2`
   (asymptotically `λ(G) ≤ 2 log₂ n + log₂ log₂ n + 1`, exponentially sharpening the linear minimum-degree bound `δ(G) < (n + 4) / 2`).
5. **`diam_two_edge_conn_eq_min_deg`** and **`half_diam_two_min_deg_bound`**: Plesník's theorem (`λ(G) = δ(G)` for every graph of diameter `≤ 2`), immediately giving that every half-connected graph of diameter `≤ 2` has a vertex `v` with `2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`.
6. **`half_vertex_cut_bound`**: every half-connected graph of order `n ≥ 11` has a vertex cut `S` leaving `G - S` disconnected on at least `2` vertices with `2 ^ (S.card + 1) ≤ (S.card + 2) * n ^ 2`.

Combined with the unconditional average-degree order bound (`avg_degree_order_bound`, forcing `2|E|/n = Ω(log n)`), every large half-connected graph is now sandwiched between `Ω(log n)` average degree and `O(log n)` global edge-connectivity and vertex-connectivity.

## Verification

Author-side clean replay of all 4 transitive modules (`Core`, `DegenerateBound`, `GeneralStructure`, `EdgeConnectivityBound`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [edge-connectivity-verification.txt](edge-connectivity-verification.txt). No independent review or upstream merge is claimed.
