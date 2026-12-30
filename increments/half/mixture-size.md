# A large side of maximum internal degree one

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Let G have a base of r ≥ 4 vertices and t ≥ r outside vertices, with **all** rt cross edges. The base is arbitrary. Partition the outside vertices into singletons and pairs, with just one edge inside each pair and no other outside edges. Then **G is not half-connected**. This includes a join with an arbitrary matching on at least r outside vertices. The previous [block-count condition](matching-exclusion.md) required at least r blocks and r ≥ 11.

[MixtureSize.lean](MixtureSize.lean) states the result using the actual edge incidences in [Rows](PairRows.lean). A singleton has the same representative in both positions. The proof of majority_matching uses the earlier concrete matching graph and requires only 2t ≥ r when t denotes the number of pairs.

## Proof

Let b be the number of outside blocks. Their simultaneous service probability is (1−2^(−r))^b by [the pair identity](PairEvents.lean). For r ≥ 11, a small number of blocks can only improve that main term. All t outside vertices supply common two-edge paths through the base. Apply the previous arithmetic exclusion at b or at r as appropriate.

For the remaining orders, [OutsideCut.lean](OutsideCut.lean) gives the error bound 2^(r−1) (9/16)^t. Indeed, a split of the base into nonempty parts of sizes s and r−s is missed by one potential intermediate vertex with probability

    2^(−s) + 2^(−(r−s)) − 2^(−r) ≤ 1/2 + 2^(−r) ≤ 9/16.

Use disjoint choices at different intermediate vertices and orient every cut by a designated root. This upper bound on the probability that the base fails to connect uses all outside vertices, even the ones that share a block.

[MixtureRange.lean](MixtureRange.lean) handles shorter ranges of t by comparison with the complete bipartite subgraph on all vertices, using the earlier [integer power intervals](join-exclusion.md). In the long range, if b already exceeds the threshold the service probability is too small. Otherwise the service probability minus the new error bound is strictly greater than half. The interval and endpoint checks are proved in the Lean kernel.

This leaves general joins and [the original question](https://mathoverflow.net/questions/516850) open. The proof uses the author's earlier count and monotonicity results with Antigravity/Gemini assistance.

[Author check](mixture-size-check.txt) and [replay](mixture-size-replay.sh). Run `lake env bash /path/to/increments/half/mixture-size-replay.sh` from a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
