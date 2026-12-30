# A rooted product bound with a boundary correction

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

For [Philip Weiss's question](https://mathoverflow.net/questions/516850), let G have n vertices and m edges. Write h(d) = 1−2^(−d). For U a vertex subset, let Z count spanning states in which every component meets the complement of U. Let J be the spanning graph keeping only edges of G with both ends in U. When U is nonempty, [FrontierBound.lean](FrontierBound.lean) proves

    Z + 2^|E(J)| ∏_{v∈U} h(deg_J(v)) ≤ 2^m ∏_{v∈U} h(deg_G(v)).

In particular, omit **any one** vertex from the product. The product on the remaining vertices is at least 1/2 in a half graph. There is no independence condition on these vertices.

## Explicit thresholds

If the average degree of a half graph is at most an integer D ≥ 1 then

    (2^D)^(n−1) ≤ 2 (2^D−1)^(n−1).

[DegreeFloors.lean](DegreeFloors.lean) gives the following upper bounds, with each integer comparison reduced by the kernel.

| Maximum allowed average degree | 4 | 5 | 6 | 7 | 8 | 10 |
| --- | --- | --- | --- | --- | --- | --- |
| Maximum possible n from this estimate | 11 | 22 | 45 | 89 | 178 | 710 |

Thus n ≥ 12 forces at least 2n+1 edges. These upper bounds need not be attained. They allow unbounded average degree and leave the full question open.

## Proof and context

Select an edge from a designated root to y in U. Delete it and branch on its state. If present, promote y to a root. The scaled product on the right obeys this exact recursion by 2h(d+1) = 1+h(d), as shown in [FrontierProduct.lean](FrontierProduct.lean). The correction is unchanged in the absent branch and nonnegative in the other. With no edge crossing to a nonempty U the count Z vanishes. For the average-degree estimate, omit a vertex of maximum degree and majorize each h(d) using the decreasing successive ratios of h. See [DegreeEnvelope.lean](DegreeEnvelope.lean).

The source-avoidance viewpoint appeared in [yuka30240's Left to Solve discussion, note 3295699](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3295698). For the classical orientation/percolation correspondence due to McDiarmid see [Linusson, Lemma 2.1](https://arxiv.org/pdf/0905.2881). For isolation and average-degree bounds see [Kao v0.2.0](https://zenodo.org/records/24644056). This formalization uses undirected edge expansion, drawing on the author's earlier work on isolation, sparse graph bounds and average degree, including work with Antigravity/Gemini. No priority claim is made.

## Verification

[Author check](frontier-check.txt) and [full build order](frontier-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/frontier-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks definitional equality against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
