# Edge pivot preserves the normalized connected count modulo three

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Let C(G) count connected spanning states of a finite simple graph with M edges. Set

    N(G) = (−1)^M C(G).

Modulo three, N is the all-terminal reliability with fair edge retention, since two is its own inverse. Every [half graph in Weiss's question](https://mathoverflow.net/questions/516850) has N ≡ −1.

## The pivot and deletion laws

Use the unswapped edge pivot of Arratia, Bollobás and Sorkin, [Theorem 12 of The Interlace Polynomial of a Graph](https://arxiv.org/pdf/math/0209045#page=7). Fix the endpoints u,v of an edge. Each other vertex has two bits recording adjacency to u,v. Toggle the edge between two such vertices exactly when their two patterns are distinct and nonzero. Leave the incidences at u,v unchanged. Call the result P.

For a graph with at least three vertices, [PivotRecursion.lean](PivotRecursion.lean) proves

    N(G) ≡ N(P)                                      (mod 3),
    N(G) + N(G−u) + N(P−v) ≡ 0                      (mod 3).

Hence a half graph requires N(G−u) + N(P−v) ≡ 1. The Lean representation builds G from an arbitrary nonempty old graph and two arbitrary subsets A,B of its vertices, first adding v with neighbors B, then u with neighbors A and v. This is the ordered-edge presentation. The order restriction in the deletion identity matters. On the single edge graph each deletion leaves a singleton and the displayed sum is not zero modulo three.

## Proof

Represent three colors by the nonzero vectors in the two-dimensional binary vector space. A pair of colors has sign +1 when equal and −1 otherwise. Extend the sign to all vectors using the determinant parity. Let W(G) be the sum over all colorings of the product of edge signs. [SpinScore.lean](SpinScore.lean) proves W is three times an integer congruent to N modulo three. It groups by the kernel partition and uses the earlier [integer-color expansion](ColorResidue.lean), based on the partition method discussed by yuka30240 in [note 3296079](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078).

Write H for the old graph and H′ for its pivoted version. The product of changed signs is the sign of the two binary vector sums over A,B. This is proved for overlapping neighborhoods as well in [AlternatingCut.lean](AlternatingCut.lean). [ThreePhases.lean](ThreePhases.lean) checks the local identities on the binary plane, and [Spoke.lean](Spoke.lean) eliminates the new labels. The resulting exact integer identities are

    W(G) + W(G−u) + W(P−v) = 3 W(H′),
    W(G) − W(P) = −3 (W(H) − W(H′)).

The factor of three on each old graph permits division followed by reduction modulo three. Only the normalized residue is asserted invariant. The exact half property is not deduced from a residue. This leaves the original question open.

For related Lean work on principal binary nullities and the two-variable polynomial, see [CharlesArnal, atlas-lean PR 40127](https://github.com/facebookresearch/atlas-lean/pull/40127). That proposal uses the convention with exchanged endpoint neighborhoods. It was closed without merge at the time checked. No source or result from it is required for this proof of the reliability congruence.

## Verification

[Author check](pivot-mod3-check.txt) and [replay script](pivot-mod3-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/pivot-mod3-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi. This does not formalize the entire interlace polynomial theory or claim priority.
