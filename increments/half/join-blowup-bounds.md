# Universal graph-join unbalancedness, lexicographic blow-up, strong product, and tensor product bounds

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 49, 29 December 2026 (UTC+8).

This establishes universal edge-connectivity, exponential unbalancedness, and bipartiteness obstructions across arbitrary graph joins `G ∨ H`, universal-set / complete-bipartite-span graphs, lexicographic products (graph blow-ups) `G[H]`, strong products `G ⊠ H`, and tensor (direct) products `G × H` in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([JoinAndBlowupBounds.lean](JoinAndBlowupBounds.lean)), building on [CartesianProductBound.lean](CartesianProductBound.lean) and [ReliabilityMonotonicity.lean](ReliabilityMonotonicity.lean), proves 18 public theorems:

1. **Universal complete-bipartite-span & graph-join bounds** (`universal_set_edge_conn_ge`, `half_universal_set_bound`, `graphJoin_edge_conn_ge`, `half_graphJoin_min_order_bound`, `half_equal_graphJoin_order_le_11`, `half_two_balanced_graphJoin_le_13`):
   - Any graph `G : SimpleGraph (Fin n)` with a complete bipartite span between `S` and `Sᶜ` is `min |S| (n - |S|)`-edge-connected; in particular, **every** graph join `G ∨ H` (for arbitrary `G : SimpleGraph (Fin m)` and `H : SimpleGraph (Fin n)`) is `min m n`-edge-connected.
   - Every half-connected graph join `G ∨ H` must be exponentially unbalanced: `2 ^ (min m n + 1) ≤ (min m n + 2) * (m + n) ^ 2` (in particular, every connected half-connected cograph splits with smaller side `O(log n)`).
   - Every half-connected equal-order join `G ∨ H` (`m = n`) satisfies `n ≤ 11` (order `≤ 22`), and every 2-balanced join (`m ≤ n ≤ 2 * m`) satisfies `m ≤ 13` (order `≤ 39`).
2. **Lexicographic products / graph blow-ups `G[H]`** (`lexProd_edge_conn_ge`, `half_lexProd_bound`, `connected_lexProd_edge_conn_ge`, `half_connected_lexProd_bound`, `half_balanced_lexProd_not_half`):
   - For any `lamG`-edge-connected `G : SimpleGraph (Fin m)` with minimum degree `≥ dG` and **any** `H : SimpleGraph (Fin n)` (even empty `I_n`), `G[H]` is `min (lamG * n ^ 2) (dG * n)`-edge-connected.
   - For **every** connected `G` (`m ≥ 2`) and **every** `H` (`n ≥ 1`), `G[H]` is `n`-edge-connected, forcing `2 ^ (n + 1) ≤ (n + 2) * (m * n) ^ 2`; in particular, whenever `2 ≤ m ≤ n` and `22 ≤ n`, `¬ IsHalfConnected (lexProd G H)`.
3. **Strong products `G ⊠ H` and tensor products `G × H`** (`cartesianProd_le_strongProd`, `strongProd_le_lexProd`, `strongProd_edge_conn_ge`, `half_strongProd_bound`, `tensorProd_bipartite_left`, `tensorProd_bipartite_right`, `bipartite_tensorProd_not_half`):
   - Proves `G □ H ≤ G ⊠ H ≤ G[H]` and lifts the Xu–Yang edge-connectivity bound and half-connected exclusion to all strong products `G ⊠ H`.
   - Proves that `G × H` is bipartite whenever either factor `G` or `H` is bipartite, excluding all such tensor products of order `m * n ≥ 3`.

## Verification

Author-side clean replay of all 22 transitive modules (`Core` through `CartesianProductBound` and `JoinAndBlowupBounds`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 18 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [join-blowup-verification.txt](join-blowup-verification.txt). No independent review or upstream merge is claimed.
