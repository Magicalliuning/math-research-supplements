# A second side-size bound from the internal edge count

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Suppose a half-connected simple graph has a partition into sides of sizes 4 ≤ r ≤ t with all cross edges present. Let e be the number of edges entirely inside the larger side. Write u=1−2^(−r). [JoinPrice.lean](JoinPrice.lean) proves

    u^t < 1/2 ≤ u^max(t−e,0),
    (2^r−1) log 2 < t ≤ 2^r log 2 + e.

Both internal graphs may be arbitrary. The first inequality is also stated with integer powers only. The lower bound on t reuses the [complete bipartite span theorem](cross-threshold.md). The upper bound implies e ≥ t−2^r log 2. Natural logarithms are used throughout. This is a necessary condition for [the original problem](https://mathoverflow.net/questions/516850).

## General estimate

Choose a nonempty root set, write U for the remaining vertices, and count the states in which every component reaches a root. Let p be the probability of that event. For i in U write dᵢ for its number of neighbors in the root set and suppose dᵢ ≥ d. If U contains e edges, then

    (1−2^(−d))^e p ≤ ∏_{i∈U} (1−2^(−dᵢ)).

[RootLift.lean](RootLift.lean) proves that adding x to the root set increases the count by a factor at most 1/(1−2^(−d)) when x has at least d ≥ 1 root contacts. Indeed, expose those d edges. All nonempty choices have exactly the same effect on the rooted condition.

Next add a single edge xy inside U. The new count is at most the sum of the two old counts obtained by promoting x or y separately to the root set. States that already succeed belong to both promoted events. States that need xy belong to at least one, since one of its endpoints must already reach a root. Divide by the doubled state count and apply the promotion bound. Induction over all inside edges gives the displayed estimate in [InsidePrice.lean](InsidePrice.lean). For the complete bipartite span choose the smaller side as the roots and all dᵢ equal to r. This proves the second half of the power bound.

[Author check](join-price-check.txt) and [full replay](join-price-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/join-price-replay.sh`. See [OriginalHalf.lean](OriginalHalf.lean) for the definition check against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
