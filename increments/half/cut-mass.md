# A sharp three-quarters bound for isolation in half graphs

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

**Let G be a half graph and partition its vertices into any k ≥ 3 nonempty classes.** If bᵢ counts all edges from class i to other classes, then

    ∑ᵢ 2^(−bᵢ) ≤ 3/4.

In particular the expected number of isolated vertices of a uniformly random spanning state of G is at most 3/4 for order at least three. The triangle attains equality and the edge on two vertices has expectation one. This answers a structural question relevant to [Weiss's problem](https://mathoverflow.net/questions/516850), leaving unbounded order open.

[Kao v0.2.0, §2](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md) gives general bounds by the second moment and Janson's inequality, and notes the value 3/4 in small orders. The result here concerns exact half. See the orientation and percolation context in [the rooted bound](frontier.md) including yuka30240's note 3295699.

## Proof

[BlockFrontier.lean](BlockFrontier.lean) counts states in which every nonempty union of the designated non-root classes has at least one open edge leaving it. Edges joining the same two classes retain their individual multiplicities. Expose a crossing edge from a root to a non-root class. In the open branch promote the latter to a root. The two branches give the product upper bound, using 2(1−2^(−b−1)) = 1+(1−2^(−b)). [BlockDegree.lean](BlockDegree.lean) proves that for every choice of root the product of 1−2^(−bᵢ) over the other classes is at least 1/2. It also treats completion from an arbitrary fixed within-class graph.

[CutMass.lean](CutMass.lean) omits a class of maximum boundary size D. For xᵢ = 2^(−bᵢ), the inequality (1−xᵢ)(1+xᵢ/6)^6 ≤ 1 shows that the sum of the remaining xᵢ is strictly below 3/4, since (9/8)^6 > 2. With at least three classes, D ≥ 2. All the terms and 3/4 are integer multiples of 2^(−D). The strict gap is therefore at least the omitted term.

## Verification

[Author check](cut-mass-check.txt) and [full build order](cut-mass-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/cut-mass-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
