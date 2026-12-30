# Running the interlace recurrences on every graph

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

This extends [the signed three-color formula](pivot-mod3.md) beyond the chosen ordered-edge presentation. [PairForms.lean](PairForms.lean) proves that an arbitrary edge can be relabeled to the first two vertices, that the full graph can be reconstructed from their neighborhoods and the remaining graph, and that the signed sum is invariant under permutations.

## Two integers

[PivotTrace.lean](PivotTrace.lean) checks simultaneous evaluation trees. Every finite simple graph has at least one such tree. At an edgeless graph of order n return the pair ((−3)^n, [n=1]). Otherwise choose an edge uv. Let P be the pivot without swapping the labels of u and v. Recursively evaluate G−u, P−v and P−u−v. If the pairs are (x,y), (u′,v′), (t,w), return (x+u′+3t, y+v′).

These are the scalar recurrences for the two-variable interlace polynomial at (3,−3) and the linear coefficient of the vertex-nullity interlace polynomial. See Arratia, Bollobás and Sorkin, [one-variable recurrence](https://arxiv.org/abs/math/0209045) and [two-variable recurrence](https://arxiv.org/abs/math/0209054). The linear coefficient is also called the gamma invariant by [Ellis-Monaghan and Sarmiento](https://arxiv.org/abs/math/0604088). The earlier [Atlas proposal](https://github.com/facebookresearch/atlas-lean/pull/40127) studies the two-variable polynomial with the swapped pivot convention. No external Lean code is needed.

## Consequences

For **every** evaluation pair (x,y), the signed three-color sum W of [the preceding proof](pivot-mod3.md) satisfies x = (−1)^n W(G). For n≥2,

    y ≡ (−1)^(n+|E|) C(G)    (mod 3).

Thus any half graph requires y ≡ (−1)^(n+1) modulo three. The proof handles orders zero and one separately through a correction term modulo nine. It proves that x and the residue of y are independent of the evaluation tree. The full independence of the integer y and the matrix state-sum characterization are outside this formalization. The test is necessary and leaves [the original unbounded-order question](https://mathoverflow.net/questions/516850) open.

## Verification

[Author check](pivot-traces-check.txt) and [replay](pivot-traces-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/pivot-traces-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions of the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
