# A relative-overlap dichotomy for the integer equation

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. [TwoArrays](TwoArrays.lean) extends the [integer reduction](arrays.md) for [Weiss's question](https://mathoverflow.net/questions/516850).

## Two uniform alternatives

Use the signed equation 2F = n! 2^M with n>0 from the integer reduction. List the k occurrences as rows S₁,…,Sₖ, each a subset of the n old indices. Repetition is allowed. Write J for their intersection and Jᵢ for the subset of Sᵢ covered by at least one **other** row.

The unbounded-order assertion is equivalent to at least one of the following alternatives.

1. There is an integer C>1 such that for every p,q ≥ 0 there is an exact solution with k ≥ p+1, |J|>q and |Sᵢ| < C^(p+1) |J| for some i.
2. For every k,d,t ≥ 0 there is an exact solution with k rows, each of size greater than d, and t |Jᵢ| ≤ |Sᵢ| for every i. Thus the proportion of neighbors exclusive to each row can be made arbitrarily close to one.

The same alternative works at all requested scales. Both can in principle hold. The first guarantees a relative lower bound at one row, with no degree comparability imposed on the others. Neither alternative has been established unconditionally.

## Selection

Use [the high-degree independent-set theorem](HighRows.lean). Suppose the second graph alternative fails for a fixed k,d,t. Put L=kt. To obtain the first for p,q choose a high-degree independent set I of size

    N = (L(p+2)+1) k.

Every vertex in I can be required to have degree greater than N 2^N q + d. Suppose for each subfamily of size at least p+1, the common intersection has size at most the size of each of its rows divided by N 2^N. Fix a row of size D. The portion of that row belonging to at least p+1 rows lies in the union of at most 2^N such intersections containing the row. Hence that portion has size at most D/N. Summing the overlaps with all rows gives at most (p+2)D. See [CommonSets](CommonSets.lean).

[Decreasing the overlap](ShrinkOverlap.lean) chooses a minimum-size remaining row and removes it and the rows whose overlap multiplied by L exceeds its size. At most L(p+2)+1 rows are removed. The minimum-size choice gives the same pair bound relative to the larger row. After k selections, summing over the other selected rows gives precisely the second alternative, a contradiction.

Thus some subfamily violates the supposed intersection bound, with more than q common neighbors. Since N grows linearly in p+1 for fixed k,t, N 2^N is bounded by C^(p+1) for the explicit constant in [PatternSplit](PatternSplit.lean). [PatternArray](PatternArray.lean) transfers the witnesses to the signed equation on the complement. Conversely any of the indicated exact solutions gives a genuine simple graph with n+k vertices.

[Author check](patterns-verification.txt) and [replay instructions](README.md#reproduction). This group uses

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence IntegerArray ArrayEquivalence CommonSets ShrinkOverlap PatternSplit PatternArray TwoArrays
