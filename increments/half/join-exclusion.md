# Excluding joins with an independent side of at least half the vertices

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

For a finite simple graph H on r vertices, write H ∨ Iₖ for the graph with H on its original vertices, k independent new vertices and all rk cross edges. The following statements concern [Weiss's exact half problem](https://mathoverflow.net/questions/516850).

* **For every r ≥ 2, every k ≥ r and every H, the graph H ∨ Iₖ is not half-connected.** See [independent_majority](IndependentSide.lean). No hypothesis on the edges within H is needed. The lower limit matters since r=k=1 gives the half graph K₂.
* **For every r ≥ 4 and every k ≥ 0 the complete split graph Kᵣ ∨ Iₖ is not half-connected.** See [split_exclusion](AllSplit.lean). This includes all six parameter pairs left over in the earlier [mod-48 analysis](split-mod48.md) when interpreted in their stated residue classes.

These exclusions apply to the stated joins. They do not resolve general split graphs with arbitrary cross edges, or the unrestricted question about unbounded order.

## Proof for arbitrary H

For k ≥ r ≥ 26 use the [integer Padé argument](power-separation.md), with the classical approximation method credited there. It rules out an infinite tail. For the bounded range of r, the following estimates control **all** values of k.

Write u=(1−2^(−r))^k. The reliability R is at most u. It is at least u−r(3/4)^k. For the smaller base orders [TipCut.lean](TipCut.lean) and [JoinCuts.lean](JoinCuts.lean) give the stronger estimate

    R ≥ u − r (1/2)^k − 2^(r−1) (3/8)^k.

If no added vertex is isolated but the graph is disconnected, a nontrivial cut of the old vertices is missed. Each new vertex must meet exactly one side. For an s versus r−s cut, this has probability

    2^(−s) + 2^(−(r−s)) − 2·2^(−r)

per new vertex. The rate is 1/2 for a singleton and at most 3/8 when both sides have size at least two. Use a fixed root to count each possible cut on just its non-root side. This argument ignores all old edges and so is uniform in H.

[FixedPower.lean](FixedPower.lean) proves the soundness of binary powering with outward integer rounding. On an interval of k, use the upper endpoint for the lower bound on u and the lower endpoint for the upper bound on the error. Once u falls strictly below 1/2, monotonicity covers the entire tail. [FinitePowerTest.lean](FinitePowerTest.lean), [JoinCases.lean](JoinCases.lean), [CutBands.lean](CutBands.lean) and [SmallJoinBands.lean](SmallJoinBands.lean) implement these interval certificates. Every numerical check is reduced in the Lean kernel.

[TinyJoins.lean](TinyJoins.lean) evaluates the old-vertex partition formula for the remaining small cases. At r=k=4 even the empty base gives 36317 connected states out of 65536, so adding any old edges cannot give half. For r=3 the exact test uses the three old edge bits and k from 3 to 5. For r=2, k=2 the [two-tree bound](two-trees.md) excludes the graph. Other k for these bases are excluded by the non-isolation bound.

## Completing the split case

The proof reuses the author's earlier [SplitClique.lean](SplitClique.lean) and [SplitMod24.lean](SplitMod24.lean), developed with Antigravity/Gemini assistance. The earlier mod-24 criterion handles 4 ≤ r ≤ 10. For r ≥ 11 apply the arbitrary-base result for k ≥ r and the previous clique reliability estimate for k < r. This combination avoids any extrapolation of the earlier modular tables.

## Verification

[Author check](join-exclusion-check.txt) and [full replay](join-exclusion-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/join-exclusion-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) attributed to @cenyejinxi.
