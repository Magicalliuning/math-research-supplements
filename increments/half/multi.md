# Prescribing a block of binary digits at fixed size

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. This extends the [independent-set calculation](stars.md) and uses the factorial valuation bound from the [coloring argument](bits.md) of yuka30240, [note 3296079](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078).

## Statement

Let a = 2^s with s ≥ 4 and v = a−1−s. Start with a complete a-partite graph, each part having at least 2s vertices. Prescribe any finite list of degrees dᵢ between 2 and a. Attach independent vertices with these degrees to the core. Their neighborhoods can be fixed **once** so that one further independent vertex of degree a can give **every** residue

    C ≡ 2^v z  (mod 2^(a−1)),     z = 0,…,a−1,

by varying just its neighbors. C is the number of connected spanning subgraphs. The order and edge count are fixed. Only the new vertices have prescribed degrees. Old degrees can change. In particular the s digits following the v trailing zeros run through all possibilities.

[FreeDigits.lean](FreeDigits.lean) proves prescribe, its equal-part construction grid_prescribe, and same_edges. [WideResidue.lean](WideResidue.lean) works for unrestricted independent neighborhoods before any are chosen.

## Why the residue has this form

For a partition p of the core let t+1 be the number of blocks, e the count of monochromatic edges, and m the number of original parts in which every vertex lies on a monochromatic edge. Then m ≥ a−(t+1), since clean representatives from distinct parts occupy different blocks. Also 2e ≥ 2s m by counting oriented edges. If t+1 ≤ a and m = 0, every vertex has to be in the block of the clean representative of its own part. See [Multipartite.lean](Multipartite.lean).

In the [signed sum](StarFormula.lean), each term contains t! times 2^e. For t ≥ a, the factorial alone is divisible by 2^(a−1). For t = a−1, a different partition pays at least s monochromatic edges. For t < a−1 the factorial has at least t−s+1 factors of two and e ≥ s m ≥ m+s−1. Thus only the natural partition can contribute modulo 2^(a−1), giving

    C ≡ (−1)^(a−1) (a−1)! ∏_i Wᵢ  (mod 2^(a−1)),

with the product over **all** new vertices. Wᵢ is the sum over old parts of 2^j−1, where j is the number of neighbors in that part.

[FanDesign.lean](FanDesign.lean) realizes a weight d+4x+y at degree d by taking x triples, y pairs, and the rest singletons from different parts, provided 3x+2y ≤ d ≤ a. Every fixed degree can therefore use an odd weight. For the last vertex of degree a use x = floor(w/4), y = w mod 4, giving weight a+w for each 0 ≤ w < a. The size constraint holds for a ≥ 16. Removing the 2^v from the factorial leaves an odd multiplier, hence an invertible one modulo a.

The theorem does not prescribe any digit above position a−2, with positions starting at zero. It leaves [the half-connected question](https://mathoverflow.net/questions/516850) open.

[Author verification](multi-verification.txt) and [replay instructions](README.md#reproduction). The minimal module order for these files is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits
