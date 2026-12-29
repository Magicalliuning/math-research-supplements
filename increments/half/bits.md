# Flipping the first unfixed binary digit by a single transposition

Liuning Peng (Magicalliuning), developed with OpenAI Codex. The underlying power-of-two coloring observation is due to **yuka30240, [Left to Solve note 3296079](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296078)**. We give a Lean formalization and combine it with the [matching determinant](rows.md) to prove a statement about changing a matching. The higher bits needed for [MO 516850](https://mathoverflow.net/questions/516850) remain uncontrolled.

## Divisibility and the next bit

Let k+1 = 2^s with s positive. Put v = ν₂(k!) = k−s. Let P be the number of **unlabeled** proper partitions into exactly k+1 nonempty independent sets. If a nonempty finite simple graph G needs at least k+1 colors, then

    C(G) ≡ 2^v P   (mod 2^(v+1)).

Here C counts connected spanning subgraphs. This includes the case of strictly larger chromatic number, with P = 0. See [first_bit](FirstBit.lean).

[PartitionColors](PartitionColors.lean) double counts the ordinary integer-color Potts sum. Given a spanning state F there are Q to the power of its component count ways to assign colors constant on components. Given a coloring there are two choices per monochromatic edge, and every other edge is absent. A color partition into t+1 classes admits Q times the falling factorial (Q−1)ₜ choices of labels. Reduction modulo Q² and cancellation of Q in [ColorResidue](ColorResidue.lean) give the congruence modulo Q with weight (Q−1)ₜ · 2^e per partition, where e is the number of monochromatic edges.

By [ColorBudget](ColorBudget.lean), t+e ≥ k. Indeed, move each vertex with an earlier neighbor of the same color to a new color labeled by such an edge. This gives a proper coloring using at most one extra color per monochromatic edge. The valuation of t! plus e is at least v+1 except at t=k and e=0. [FactorCost](FactorCost.lean) proves this using the recurrence for the number of twos in a factorial. Choose Q a sufficiently large multiple of 2^(v+1). In the exceptional case the weight is congruent to 2^v modulo 2^(v+1), giving the claimed bit.

## A change at fixed degree parameters

Take any [regular columns](UnitColumns.lean) on the two-clique construction. Each column j either contains its diagonal entry and has no earlier entries, or contains all entries except its diagonal entry. For every ordering π of the matching, C(Gπ) is divisible by 2^v because the long row is a clique of order k+1.

Moreover there are π and a single transposition of long-row labels taking π to σ such that

    2^(v+1) divides C(Gπ),   2^(v+1) does not divide C(Gσ).

If no such transposition were possible, all permutations would yield the same residue modulo 2^(v+1), since there are only two possibilities and transpositions generate the group. Every centered signed sum would then be divisible by 2^(v+1) when centered at an attainable count. Its absolute value k! rules this out. Consequently the parity of the number of proper partitions can also be flipped by a single transposition. This is an existence statement about at least one pair of assignments. It does not allow an arbitrary initial ordering or guarantee more than one extra factor of two.

See [wire_bits and color_toggle](BitSwap.lean), [author build](bit-verification.txt) and [replay instructions](README.md#reproduction).
