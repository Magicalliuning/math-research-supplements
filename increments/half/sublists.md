# All sublists must admit simultaneous integer bounds

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. This is a strengthening of the [neighborhood equation](bags.md) using [simultaneous deletion](robust.md).

## Exact equivalence

[Weiss's infinitude assertion](https://mathoverflow.net/questions/516850) is equivalent to the following statement.

For every k ≥ 1, d ≥ 0 and q ≥ 1, choose a nonempty connected simple graph H and k subsets Sᵢ of its vertices, each of size greater than d. For any sublist V without reused indices let C(V) be the signed count of [the multiplicity formula](bags.md). Define

    T(V) = 2^(|E(H)| + sum of the sizes in V).

The complete list S must satisfy **2 C(S) = T(S)**. In addition every sublist V must satisfy

    q |2 C(V) − T(V)| < T(V).

The empty list is allowed, so H itself is in the interval. Repeated neighborhoods may be selected at different indices. The same H and the same k neighborhoods work simultaneously for all sublists. The quantifier q precedes the choice of the data, so there is no permission to choose q larger than the final edge denominator after seeing the graph.

## Proof

[ProjectStates](ProjectStates.lean) proves that restricting a fair state to an induced graph has the uniform law on that graph's own edge subsets. Conditioning on absence of all external edges leaves the induced event independent. [AllRestrictions](AllRestrictions.lean) identifies every retained sublist with the induced graph obtained from the original labeling. The single exceptional event in the deletion theorem bounds every difference in probability. [StableArrays](StableArrays.lean) chooses the tolerance below both 1/2 and 1/(2q), proves connectedness of the old graph and clears each denominator separately. Conversely the full exact identities already yield witnesses of unbounded order.

The existence of these data for every triple k,d,q remains unresolved. Approximations at all sublists with no exact identity at the full list do not suffice.

[Author verification](sublists-verification.txt) and [replay instructions](README.md#reproduction). The module order for this result is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence Retain Representatives ContactCap CellPacking SpareVertex DeletionBound ConnectedCore ThinDominators ConnectDominators GroupRisk RiskSum LowProbability LocalCuts Chunks CheapDeletion Robust ProjectStates AllRestrictions StableArrays
