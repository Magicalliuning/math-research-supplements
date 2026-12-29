# A two-way reduction for all finite simple graphs

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. This combines the [independence bound](independence.md), the [neighborhood multiplicity formula](bags.md) and the classical integer-color partition expansion. See [yuka30240 on the partition method](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078) and [Kao on independent-set isolation](https://github.com/koolkao/half-connected-graphs/blob/b3377d297/NOTE.md).

## The integer question

For **every** pair of nonnegative integers k,d, find an integer n>0, a set E of unordered pairs of distinct indices in {0,…,n−1}, and nonnegative integer multiplicities u(S) indexed by all subsets S of these indices. Require

    ∑_S u(S) = k,        u(S)>0 implies |S|>d.

For each map c from the n indices to the n labels 0,…,n−1 define

    l = number of distinct values of c,
    e = number of pairs in E whose labels agree,
    W(c,S) = ∑_{x∈S} 2^|{y∈S : y<x and c(y)=c(x)}|.

Let

    M = |E| + ∑_S u(S) |S|,
    F = ∑_c (n−l)! (−1)^(l−1) (l−1)! 2^e ∏_S W(c,S)^u(S).

The remaining equation is **2F = n! 2^M**. All sums and products are finite. A zero exponent contributes a factor of one, including when the base is zero.

[original_iff](ArrayEquivalence.lean) proves that solvability for every k,d is equivalent to the [unbounded-order question](https://mathoverflow.net/questions/516850). Thus a single k,d with no solution at any n would disprove the original assertion. Fixing a particular n or restricting the allowed pairs does not suffice for that purpose. The existence of the required arrays remains open.

## Why both implications hold

Given the arrays, make one new vertex per occurrence of S with neighborhood S. [factory](IntegerArray.lean) constructs a simple graph on n+k vertices with M edges and F equal to n! times the exact connected count. Indeed, each partition into l blocks can be labeled in n!/(n−l)! ways. The factor (n−l)! compensates for this multiplicity. Cancel n! to get the half condition. Increasing k forces unbounded order.

Conversely, by [unbounded_stable_iff](IndependenceBound.lean) arbitrarily large half graphs contain arbitrarily large independent sets. At most 2·2^d−1 vertices in such a set can have degree at most d. Otherwise the chance all of those are non-isolated is at most (1−2^(−d))^(2·2^d) ≤ 1/3. This contradicts the half condition. Select exactly k higher-degree independent vertices, leaving a nonempty complement. [Reindex](Reindex.lean) and [HighRows](HighRows.lean) identify them as the added vertices while preserving each degree, the edge count and the connected count. [BagEquivalence](BagEquivalence.lean) groups their actual neighborhoods into integer multiplicities. This argument permits arbitrary prescribed growth of d with k.

The n here is the number of old indices. The graph has n+k vertices. There is no claim that every sufficiently large total order occurs.

[Author verification](arrays-verification.txt) and [replay instructions](README.md#reproduction). For these results the module list is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence IntegerArray ArrayEquivalence
