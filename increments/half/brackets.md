# A simultaneous one-edge bracket for every ordering of the matching

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in mathematics, Lean code and testing. This construction combines a growing minimum degree, uniform control of the probability, and an exact signed identity. It leaves [the original question](https://mathoverflow.net/questions/516850) open. In fact the inequalities certify that **none of the bracket endpoints is an exact half graph**.

## Theorem

Choose integers m ≥ 16 and s ≥ 2 with 2^s ≤ m. Put k = 8m, n = 3k+1 = 24m+1 and q = 2^(−m). Here m sets the precision and does not denote the number of edges. There are two families of simple graphs Lπ and Rπ on n vertices indexed by the permutations of k+1 labels. All members have minimum degree at least s. The same missing edge e can be added to Lπ to obtain Rπ for every π. Write R(G) = C(G)/2^|E(G)| for the proportion of connected spanning subgraphs. Simultaneously for every π,

    1/2 − q < R(Lπ) < 1/2 − q/16,
    1/2 + q/16 < R(Rπ) < 1/2 + q.

For the actual integer counts,

    ∑π sign(π) C(Lπ) = ∑π sign(π) C(Rπ),

and the absolute value of either sum is k!. The absolute value is unchanged if a fixed integer is subtracted from the counts inside either sum. This includes centering each family at its own half target. In each family the counts vary with π.

See [row_bracket and bracket_excludes](RowBracket.lean), [axiom checks](bracket-verification.txt) and [replay instructions](README.md#reproduction). The theorem concerns all permutations, with no claim that the resulting graphs are pairwise nonisomorphic. The precision in probability does not imply precision of one integer state.

## Proof

Use the [three-row construction](rows.md). Rows A and B are cliques of orders k+1 and k. The third row I is independent. Vertex Iⱼ connects to Bⱼ and a specified set of A vertices. Each ordering adds the k matching edges A_{π(j)}Bⱼ, with indices j from 1 through k.

If the degrees on I are dⱼ, let P be the product of 1−2^(−dⱼ). The non-isolation events on I have disjoint edge sets. All must occur for connectivity, and they suffice when the two cliques are internally connected and at least one matching edge is open. In a clique of size t a given vertex fails to reach the root with probability at most (3/4)^(t−2) by the independent two-edge paths. A union bound gives

    P − E(k) ≤ R(G) ≤ P,
    E(k) = (k+1)(3/4)^(k−1) + k(3/4)^(k−2) + 2^(−k).

The [finite probability proofs](FairStates.lean), [path bound](CliqueEstimate.lean), [independent stars](IndependentStars.lean) and [row estimate](RowEstimate.lean) all use the original simple-graph sample space.

The first r vertices of I receive independently chosen degrees dⱼ between s and m+6. Give Iⱼ the consecutive A neighbors starting at Aⱼ, with dⱼ−1 such neighbors. Reserve one further column for the final change, with degree m on the lower side and m+1 on the upper side. Every remaining vertex of I receives all long-row neighbors except the corresponding Aⱼ. Its degree is k+1. The [matrix](UnitColumns.lean) from the signed-sum theorem becomes lower triangular after subtracting column zero from the remaining columns that start with one. The diagonal is ±1 and the one-edge change takes place strictly below it, so [both determinants agree](RowSwitch.lean).

For completeness, [DyadicTune](DyadicTune.lean) chooses the initial product P₀ between θ = 1/2+3q/8 and θ+q/64, including the lower endpoint. Start at degree s, taking factors until the next one would put the product below θ. This takes fewer than 2·2^s factors. Increasing the degree by one requires at most two additional factors, since (1−u/2)^3 ≤ 1−u for 0 ≤ u ≤ 1/4. At degree m+6 this gives the desired interval with r ≤ 4m+12. Thus all chosen columns fit within k+1 positions.

Finally [RowPrecision](RowPrecision.lean) gives E(k)+k·2^(−k−1) ≤ q/64. This covers the clique and matching error as well as the high-degree padding vertices. Multiplying P₀ by 1−q or 1−q/2 and applying the error bound proves both strict brackets. The greedy choice of factors also appears in the author's earlier approximation work. The simultaneous signed identity is what links this calculation to the matching problem.
