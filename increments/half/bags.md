# An exact integer formulation for independent neighborhoods

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This extends [independent-set elimination](stars.md) and [the repeated tests](even.md). It retains the integer data lost by using only [the non-isolation law](probe.md).

## Any nonempty simple core

Fix an old graph G, optionally a fixed list of independent vertices with prescribed old neighborhoods, and k further independent vertices. Write t(S) for the multiplicities in the fixed list and u(S) for nonnegative integer multiplicities to be selected, indexed by concrete subsets of old vertices. There are no edges among any of the new vertices. One may specify allowed subsets, and additive constraints such as counts of each degree or numbers of incidences with selected old vertices.

For each old partition p with h+1 blocks let e(p) count old edges lying inside blocks and let W(p,S) count nonempty subsets of S contained in one block. Put

    M(p) = ∏_S W(p,S)^(t(S)+u(S)).

With specified total edges m and connected count z, [spectrum](BagReduction.lean) gives an equivalence with the following integer system, including the allowed subsets and the additive constraints.

    ∑_S u(S) = k
    |E(G)| + ∑_S |S| (t(S)+u(S)) = m
    ∑_p (−1)^h h! 2^e(p) M(p) = z.

Replace the last line by twice the sum equaling 2^m for the exact half predicate. In the forward direction count vertices by their neighborhoods. In the reverse direction make one distinct vertex per occurrence. [NeighborhoodBag](NeighborhoodBag.lean) proves realization by indexing the disjoint sum of the occurrence sets. Integer multiplicities matter. Counts of neighbors in three parts alone need not determine M(p) for every partition.

## The three-part family and the missing correction

Use the complete tripartite core of [the residue construction](even.md), each part of size at least 2K. Fix its representatives. Include K copies of each test before the independent additions above. Add the test edges separately to the edge equation. Let p₀ be the partition into the three original parts and B(p) the product of all test weights, taking one copy of each indexed test. The full old-partition coefficient is

    A(p) = (−1)^h h! 2^e(p) B(p)^K.

For p ≠ p₀, 2^K divides A(p) by [exact_division](CarryTerms.lean). The exact count is

    2 B(p₀)^K M(p₀) + 2^K ∑_{p ≠ p₀} (A(p)/2^K) M(p).

[PanelReduction](PanelReduction.lean) proves both directions for any chosen count condition and in particular for the original half predicate. This extends the digit computation to include all other terms. It applies to the three types of loads and any further choices of neighborhoods. Solving the low congruence alone still leaves the entire signed correction. This is a reduction for the stated families. It does not settle [unbounded order](https://mathoverflow.net/questions/516850).

[Author verification](bags-verification.txt) and [replay instructions](README.md#reproduction). For these theorems use the following module order.

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits OddSupport CompareParts RepeatedTests ThreeWeights AllWords EvenResidues NeighborhoodBag BagReduction CarryTerms PanelReduction
