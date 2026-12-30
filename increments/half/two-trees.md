# A complementary pair of connected spanning states

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

For [Philip Weiss's question](https://mathoverflow.net/questions/516850), count **ordered** red-blue colorings of all edges of a finite simple graph G. Each color spans the original vertex set. Let M be the number of edges, C the connected spanning subgraph count, B the number of colorings where both colors are connected and D the number where both are disconnected.

## Exact balance and a packing consequence

[Opposite.lean](Opposite.lean) proves the integer identity B + 2^M = 2C + D. Consequently the half condition is equivalent to B = D, with no order assumption. More quantitatively, if x and y are distinct nonadjacent vertices of a half graph, then

    B / 2^M ≥ 2^(-degree(x)-degree(y)).

Indeed all edges at x may be assigned to one color and all at y to the other. These requirements are independent. The resulting event forces both colors to be disconnected. The same proof works for any two necessary conditions for connectivity supported on disjoint edge sets, using the product of their failure probabilities.

[TreePair.lean](TreePair.lean) proves that **every half graph on at least four vertices contains two edge-disjoint spanning trees**. The noncomplete case follows from positive D. In the complete case, choose distinct a,b,c,d. Use the star at a without ab and with the extra edge bc. Its complement connects all vertices via b, using d to reach c. Mathlib supplies a spanning tree in each connected state. The order restriction matters for the half examples on two and three vertices.

[CrossingRank.lean](CrossingRank.lean) gives the resulting inequality for every partition into k nonempty classes. There are at least 2(k−1) physical crossing edges, even when several connect the same classes. In particular for every spanning graph H, the number of edges of G outside H is at least twice the component count of H minus two. The projection proof counts original edges before identifying parallel images.

## Scope and verification

These are necessary conditions. The existence of arbitrarily large half graphs remains open. This builds on the earlier [independent-star calculation](IndependentStars.lean) and the complementary edge-count argument in [SparseEdgeAndWheels.lean](SparseEdgeAndWheels.lean). For earlier structural bounds see [Kao v0.2.0](https://zenodo.org/records/24644056). No priority claim is made.

[OriginalHalf.lean](OriginalHalf.lean) checks the definitions and quantifiers of the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by definitional equality. The upstream statement is credited to @cenyejinxi. See the [author-side check](two-trees-check.txt) and [replay script](two-trees-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/two-trees-replay.sh`. The check covers only the modules listed in the verification file.
