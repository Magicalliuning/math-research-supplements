# Many binary residues in a common interval about one half

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This combines the [multipartite residue theorem](multi.md) and a direct estimate for random spanning states. The partition valuation method builds on [yuka30240's coloring criterion](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078).

## Simultaneous statement

Let s ≥ 4, a = 2^s, v = a−1−s, and 8m = 2sa. There exist simple graphs G_z indexed by all integers z with the following properties.

* They have a common order n between 8m+1 and 12m+13 and a common number of edges. Each has minimum degree at least s.
* Every connectivity probability lies in [1/2 − 2^(−m−6), 1/2 + 2^(−m−6)).
* The connected spanning counts satisfy C(G_z) ≡ 2^v z modulo 2^(a−1).

In particular z=0 guarantees a−1 trailing zeros while attaining the same real precision. The result covers every binary word of length s above the first v zeros. It does not imply an exact hit at one half. With E edges, the desired count is 2^(E−1), and the uncontrolled gap between the two estimates is large.

[GridChoice.lean](GridChoice.lean) proves near_half and the stronger simultaneous theorem for any center y in (1/3,3/4] and any part size b ≥ 2s with ab=8m. The final degree-a vertex can vary its neighbors while the entire remaining graph stays fixed. The bound on the real interval holds for **every** such neighborhood.

## Construction

Use a complete a-partite core with b vertices in each part. The remaining vertices form an independent set. Each contributes a non-isolation factor 1−2^(−d) at degree d. By [StarProbability](StarProbability.lean) their product upper-bounds the connectivity probability. The difference is at most the probability that some old vertex fails to reach a fixed old root. Each old pair admits at least ab−2b two-edge paths using disjoint edge pairs. Thus [GridProbability](GridProbability.lean) bounds this probability by ab times (3/4)^(ab−2b). [GridBounds](GridBounds.lean) proves the error is at most 2^(−m−6).

Compensate for the last vertex by tuning the other factors to y/(1−2^(−a)) using [DyadicTune](DyadicTune.lean). For degrees between 2 and (a−1)(b−1), [LargeFans](LargeFans.lean) permits an odd partition weight. In particular when the degree is large one may occupy all but one part and distribute the neighbors as evenly as possible among those parts. This leaves the last vertex free to prescribe the residue.

[Author verification](proximity-verification.txt) and [reproduction instructions](README.md#reproduction). To check this group alone, use the following list in the replay loop.

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability GridProbability LargeFans GridBounds GridChoice
