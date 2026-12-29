# Independent vertices and edge-disjoint neighborhoods

Liuning Peng (Magicalliuning) with assistance from OpenAI Codex. This uses the classical integer-color Potts expansion and the partition approach also used by [yuka30240 in note 3296079](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078). The subject is [Weiss's question](https://mathoverflow.net/questions/516850). No priority claim is made.

## Exact count

Fix a nonempty finite simple core G. Add k independent vertices with neighborhoods S₁,…,Sₖ in G. The Sᵢ can be empty, overlap or repeat. For a partition p of the old vertices put t = number of blocks minus one and let e be the number of old edges inside blocks. Define

    W(p,S) = ∑_{x∈S} 2^(number of earlier y∈S in the same block as x)
    C = ∑_p (−1)^t t! · 2^e · ∏_i W(p,Sᵢ).

Here C is exactly the connected spanning count. Each nonempty subset of S contained in one block is counted at its last vertex. In particular a block containing j elements of S contributes 2^j−1. [StarExtension](StarExtension.lean) numbers the enlarged graph and sums over independent choices of new colors. [StarWeights](StarWeights.lean) gives one factor Q+W per vertex before reducing modulo the positive integer Q. [StarFormula](StarFormula.lean) derives the signed identity by taking Q large enough and proves that twice the displayed sum equals the total number of states if and only if the constructed graph is half-connected.

## A divisibility theorem

Now suppose each Sᵢ has even size and induces a clique in G, with each pair of sets intersecting in at most one vertex. Let L be any subgraph on the old vertices omitting all edges inside the Sᵢ. Then

* 2^k divides C.
* If L requires at least a+1 = 2^s colors with s positive, then 2^(k+ν₂(a!)) divides C.

For a fixed partition, W equals the size of Sᵢ whenever those vertices are in distinct blocks. Otherwise a monochromatic edge inside Sᵢ supplies a factor of two. [StarPacking](StarPacking.lean) injects the indices of such collisions into monochromatic edges outside L. They therefore leave all factors coming from L available for the [chromatic argument](bits.md).

These are lower bounds on the number of trailing zeros. They do not force the much larger power of two required at half. Overlapping neighborhoods are allowed in the signed identity. The private-edge assumption is used for the divisibility result.

[Author check](stars-verification.txt) on Lean 4.33.1 and [replay instructions](README.md#reproduction). To reproduce just this group, use the module loop in replay.sh with the following list.

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking
