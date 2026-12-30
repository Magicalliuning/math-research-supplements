# Independent vertices and matched pairs obey the same large-core obstruction

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Let H be any graph on r old vertices. Outside H take b disjoint blocks. Each block is either a single vertex or a pair with one edge. Attach every outside vertex to every old vertex. Edges between distinct outside blocks are forbidden. Retain all individual host edges independently with probability one half.

* For **r ≥ 11 and b ≥ r**, every mixture of these two kinds of blocks is excluded from [Weiss's half-graph problem](https://mathoverflow.net/questions/516850). The base H is arbitrary. See [mixed_exclusion](MixedWindows.lean).
* For **r ≥ 5 and t ≥ r**, H joined to t disjoint edges is excluded. The base is still arbitrary.
* For **r ≥ 4 and all t ≥ 0**, the complete graph Kᵣ joined to t disjoint edges is excluded. See [AllMatching.lean](AllMatching.lean). This closes the cases left by the earlier [modular matching analysis](matching-join-mod24.md).

Here b counts blocks. A matched pair contributes one to b and two to the number of outside vertices. These estimates impose no conclusion about arbitrary edges among outside vertices. The unrestricted problem remains open.

## Why the main term is unchanged

Call a block served if each vertex of the block can reach H using the internal edge, if present, and a single cross edge. For a singleton this event has probability u = 1−2^(−r). For a pair let A,B denote the events of having a retained direct attachment to H at the respective endpoints. With the matching edge absent, both are required. With it present, either suffices. Thus the service probability is

    (Pr(A and B) + Pr(A or B))/2 = (Pr(A) + Pr(B))/2 = u.

This identity only needs the internal edge to be fair and independent of the direct attachments. [PairEvents.lean](PairEvents.lean) proves it on simple graphs. The incidence sets of different blocks do not overlap, so the probability of simultaneous service is u^b.

Let t′ be the number of available common intermediate vertices for all pairs of old vertices. A union bound on missing two-edge paths from one old vertex gives

    u^b − r(3/4)^t′ ≤ R ≤ u^b.

[PairRows.lean](PairRows.lean) proves both directions. We may take t′ = b in all cases, and t′ = 2b with all blocks paired. The integer separation estimate from [the Padé argument](power-separation.md) handles base orders at least 26. For smaller orders the new intervals use the [earlier integer rounded powers](FixedPower.lean), with all endpoint comparisons checked in the kernel.

[MatchPresentation.lean](MatchPresentation.lean) verifies the hypotheses on the actual [matching join](MatchingJoin.lean). For clique cores the earlier matching estimates cover t < r when r ≥ 7, and the earlier mod-12 theorem covers 4 ≤ r ≤ 6. This work reuses those results developed with Antigravity/Gemini assistance. See also the [single vertex duplication result](true-twins.md) for a related local comparison.

## Verification

[Author check](matching-exclusion-check.txt) and [replay script](matching-exclusion-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/matching-exclusion-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
