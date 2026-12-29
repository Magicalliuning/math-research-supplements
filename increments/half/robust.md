# A common exceptional event for all deletions

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. This strengthens the [connected-core reduction](connected-core.md) of [Weiss's question](https://mathoverflow.net/questions/516850). See also related work on [connected domination](https://www.sciencedirect.com/science/article/pii/S0166218X13003016). The argument below controls the number of vertex groups whose deletion is harmful in a random spanning state.

## Theorem

The original assertion is equivalent to the following statement. For every k ≥ 1, degree floor d ≥ 0 and real ε > 0, there is an exactly half-connected G of order greater than k and an independent set I of k vertices of degree greater than d such that

    Pr[there exists J ⊆ I for which connectivity of F and F−J differs] < ε.

F is one uniformly random spanning subgraph of G. Deleting J uses the same retained edges in all comparisons. Both directions of change are included. [Robust.lean](Robust.lean) proves robust_iff and the corresponding bound on the probability difference for each subset. The original exact half predicate is retained. It is open whether the required families exist.

## Bounding the probability

Pack disjoint independent k-sets of high-degree vertices maximally. Let B be this family, X its union and Y the remaining vertices. For a group J let risk mean that F is connected and F−J is disconnected. Fix L ≥ 1 and suppose all vertices of X have degree at least L⁵ in G, and every independent set in Y has size at most r with r positive. [CheapDeletion](CheapDeletion.lean) proves

    L ∑_{J∈B} Pr[risk(J)] ≤ 9 k |B| + 2 L · 2^(8r).

1. In a connected F, add to Y a small set of vertices of X so the result dominates F. Greedily add vertices that cover at least L new vertices. Count incidences with the rest to bound the number left to add by |X|/L plus the number with sampled degree below L². See [ThinDominators](ThinDominators.lean).
2. Join the dominating set by adding at most two vertices per component merge. A harmful group must meet the selected vertices, since deleting outside a connected dominating set preserves connectivity. [ConnectDominators](ConnectDominators.lean) and [GroupRisk](GroupRisk.lean) bound the cost using the number of cuts of Y with no sampled edge crossing them.
3. [RiskSum](RiskSum.lean), [LowProbability](LowProbability.lean) and [LocalCuts](LocalCuts.lean) average the bound exactly. A vertex of degree at least L⁵ has L² disjoint blocks of L³ incident edges. Low sampled degree forces some block to be empty. The expected number of missed cuts in Y is at most 2^(8r) by the [induced cut estimate](independence.md).

For fixed k,d,L choose a degree threshold D at least d and L⁵. By [Chunks](Chunks.lean), maximality and the independent-set isolation inequality permit r = k + 2·2^D, independent of order. Since unbounded order forces unbounded independence, arbitrarily large packings exist. Taking L large and then the packing large makes some group's risk arbitrarily small. For a connected F and independent I, if F−I is connected then every smaller deletion retains connectivity. In the opposite direction of change, some vertex of I must be isolated in F. Raising D makes this probability small simultaneously for all deletions.

[Author verification](robust-verification.txt) and [replay instructions](README.md#reproduction). The module order for this result is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence Retain Representatives ContactCap CellPacking SpareVertex DeletionBound ConnectedCore ThinDominators ConnectDominators GroupRisk RiskSum LowProbability LocalCuts Chunks CheapDeletion Robust
