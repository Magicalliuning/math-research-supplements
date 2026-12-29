# Every even residue at common order and edge count

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. The argument uses [the independent-set formula](stars.md) and the partition viewpoint from [yuka30240, note 3296079](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078).

## Result

For each K ≥ 2 take the complete tripartite graph on three parts of size 2K. Add 12K² fixed independent vertices and K−1 further independent vertices, the latter all of degree 2K. One can choose their neighbors in the old graph so that at a common order of 12K²+7K−1 and a common number of edges **every even residue modulo 2^K** occurs as the count of connected spanning subgraphs. Only the K−1 final neighborhoods need vary.

[EvenResidues.lean](EvenResidues.lean) gives the explicit construction in concrete with k=K−1. The more general all_even allows larger parts, other common degrees and any fixed additional list of independent vertices with odd weight at the natural partition. The number of classes in the core remains three, however large the modulus. This controls all positions 1 through K−1, numbering from zero. Exact equality at half remains open.

## Testing a partition

For each old vertex x in part A, put F equal to the union of the other two parts. Fix a representative r of A. Test the two neighborhoods F∪{x} and F∪{x,r}. For each neighborhood use K separate new vertices. A repeated neighborhood is allowed in a simple graph since its centers are distinct.

For a partition p of the old graph, [OddSupport](OddSupport.lean) proves that the weight W of a neighborhood has the parity of the number of blocks it meets. The natural partition gives odd weights for all tests. Suppose fewer than K old edges lie inside blocks. In every part there is a vertex incident to none of these edges, since fewer than 2K vertices are incident to them in total. If all tests are odd, applying the first test there shows F meets an even number of blocks. Applying it at x shows x has a block disjoint from F. The second test then forces x and r into the same block. Doing this in every part identifies the natural partition. See [CompareParts](CompareParts.lean).

[RepeatedTests](RepeatedTests.lean) consequently leaves only the natural partition in the signed sum modulo 2^K. Every other term either has K factors of two from old edges or receives them from K copies of a failed test. The result is 2 times a fixed odd multiplier times the product of the adjustable weights.

## Selecting the digits

With d neighbors in one part the weight is 2^d−1. With loads (2,d−2,0) it is twice an odd integer for d≥4. With loads (j,1,d−1−j) the weight differs from the one-part option by 2^j modulo 2^(j+1) when 2j+2 ≤ d. [ThreeWeights](ThreeWeights.lean) realizes all of these on actual sets of neighbors.

[AllWords](AllWords.lean) proves the product assertion by induction on the requested precision. For an even target after removing the common factor 2, use the twice-odd option and remove one digit. For an odd target, use the one-part option, match the lower digits recursively and switch the final weight if needed. The remaining multiplier is odd, so this changes precisely the next bit modulo the requested power of two.

[Author verification](even-verification.txt) and [replay instructions](README.md#reproduction). For this result alone use the following module order.

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits OddSupport CompareParts RepeatedTests ThreeWeights AllWords EvenResidues
