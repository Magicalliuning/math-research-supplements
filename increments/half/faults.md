# Protecting the old connections in every neighborhood

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This extends the [simultaneous-deletion theorem](robust.md) for [Weiss's problem](https://mathoverflow.net/questions/516850) and uses the maximal separation argument from earlier work of the author on cut ratios.

## Theorem

The original unbounded-order assertion is equivalent to the following statement for every k≥1, d,t≥0 and ε>0. There is an exactly half-connected graph G of order greater than k with an independent k-set I of vertices of degrees greater than d, such that the core G−I is connected and

1. For each v∈I, any two of its neighbors remain joined in G−I even after deleting any t or fewer edges.
2. For every edge set D of size at most t and every J⊆I, G−D is connected if and only if (G−D)−J is connected.
3. On a uniformly random spanning state F, the probability that some J⊆I changes connectivity upon deletion is less than ε.

The second statement preserves the answer in both directions. There may be small cuts elsewhere in the graph. The edge bound t is chosen before the graph.

## Why a small separator would cost probability

Take x,y adjacent to v∈I. Assume deleting D in the core separates them. For every state whose core is connected, retain a maximal subset of its edges keeping x,y separate in the core, keeping all old choices outside D. In the resulting core every vertex reaches x or y. Otherwise an edge of the original connected core leaving these two components could be added without joining x to y. Restore vx and vy. The state now has a disconnected core and is connected after adding v back to the core. Thus at least one of the two deletions I and I minus v changes the decision.

The new state and the old choices on D, vx and vy recover the original state. There are at most 2^(|D|+2) possible records. See [LocalRepair](LocalRepair.lean) and [CutRepairCost](CutRepairCost.lean). Consequently if the probability of any change under sub-deletion is below 2^(−t−4), no separator of size at most t exists between x and y. Indeed the core success probability exceeds one quarter, whereas the editing bound would put it below one quarter.

[StrongRows](StrongRows.lean) uses the simultaneous-deletion theorem with a sufficiently small tolerance. [Faults](Faults.lean) raises the degree floor so every selected vertex retains a neighbor. All remaining neighbors of any removed vertex can reach one another in the core, so the removed vertex contributes no connection between distinct components. The reverse implication to unbounded order follows from the arbitrarily large k. Existence of the required graphs remains open.

[Author verification](faults-verification.txt) and [replay instructions](README.md#reproduction). The module order for this result is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound NeighborhoodBag Reindex HighRows BagEquivalence Retain Representatives ContactCap CellPacking SpareVertex DeletionBound ConnectedCore ThinDominators ConnectDominators GroupRisk RiskSum LowProbability LocalCuts Chunks CheapDeletion Robust ProjectStates AllRestrictions StableArrays LocalRepair CutRepairCost StrongRows Faults
