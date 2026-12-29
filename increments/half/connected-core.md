# A connected core can be required

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This strengthens the [two-way reduction](arrays.md) of [Weiss's question](https://mathoverflow.net/questions/516850). An independent set whose deletion leaves a connected complement is often called a nonseparating independent set. For work on that parameter in planar graphs see [Kowalik and Mucha](https://arxiv.org/abs/1207.4666). The argument here uses arbitrary finite connected simple graphs and a restriction on low-degree vertices.

## What can be imposed simultaneously

The original infinitude assertion is equivalent to the following statement. For every k,d ≥ 0 there is a **connected** finite core G and a list of k independent new vertices with neighborhoods in G, each larger than d, such that the resulting graph is half-connected.

[ConnectedCore.lean](ConnectedCore.lean) proves the forward construction and the full equivalence with the signed equation on [neighborhood multiplicities](bags.md) using a connected G. Thus arbitrary independent-set size and any degree floor can be requested even when the old core must remain connected. Its order is not fixed. No solution of the resulting integer equation in general is claimed.

## A bound for ordinary connected graphs

Let H have order at least two, and suppose every nonseparating independent set has size at most r. If every independent set contains at most m vertices of degree at most 4(r+1), then

    α(H) ≤ 6r + 2m.

Here α is the ordinary independence number. [DeletionBound.lean](DeletionBound.lean) proves this as alpha_bound. For a half graph, [the non-isolation bound](HighRows.lean) permits m = 2·2^(4(r+1)). The [independence theorem](independence.md) then bounds the order for fixed r.

## Proof

Fix a maximum independent set A of size α. Use representatives outside A, with at most one per component after deleting A. At least α+1−r such representatives exist. In fact for each subset R of A, one can select at least |R|+1−r representatives outside A in distinct components after deleting R. If the complement is connected the assertion follows from the cap r. Otherwise some vertex of R has neighbors in two different components. Reinsert it, use induction and add a representative on one side of the restored split. See [Retain](Retain.lean) and [Representatives](Representatives.lean).

For a selected family U after deleting A, each vertex x in A contacts at most r+1 of its components. Indeed after restoring x, the same lemma supplies at least α−r representatives from distinct components, at most one in the component of x. All other representatives can be combined with one vertex from each component contacted by x to form an independent set. Maximal cardinality gives the claim. Double counting now leaves at most α/2 components with at least 2(r+1) contacts in A. See [ContactCap](ContactCap.lean).

The number of represented components that are not cliques is at most α−|U|. Each such component permits two nonadjacent representatives instead of one. See [CellPacking](CellPacking.lean). At most m representatives have low degree. In each remaining clique, its size exceeds the number of contacts by at least two. Retain one witness for every contact and one fixed member. A spare vertex can be removed. All these removals can be made simultaneously since any two surviving neighbors of a removed vertex can still reach each other through the retained clique. By [SpareVertex](SpareVertex.lean) there are at most r remaining cliques.

Putting the bounds together gives |U| ≤ α/2 + (α−|U|) + m + r and hence the stated bound. For half graphs, unbounded order now forces unbounded nonseparating independence number. Every subset of a nonseparating independent set also has connected complement. Taking sufficiently many candidates lets us retain k with degrees exceeding d. The converse follows by counting vertices.

[Author verification](connected-core-verification.txt) and [replay instructions](README.md#reproduction). The module order for this group is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence Retain Representatives ContactCap CellPacking SpareVertex DeletionBound ConnectedCore
