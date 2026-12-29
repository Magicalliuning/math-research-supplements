# Why one terminal pair cannot fill four consecutive counts

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. This is an obstruction to one method of interpolation in [MO 516850](https://mathoverflow.net/questions/516850). The unbounded-order question remains open.

Fix a finite simple graph H and distinct vertices a,b. For any set X of internal vertices, switch the edges from X to a,b. Private contacts in X move to the opposite terminal. Double contacts and the possible edge ab stay unchanged. Consider the set of counts C of connected spanning subgraphs over **all** such choices X, including the empty choice.

## Dichotomy

* If the common wired count Y is odd, every **positive** C is odd.
* If Y is even, there is at most one **distinct odd value** of C. When such a value exists, a and b have no common neighbor.

It follows that the set of attainable counts contains no four consecutive integers, including the case starting at zero. In a family containing a half graph with m ≥ 2 edges, the target 2^(m−1) is even and positive. The two neighboring counts 2^(m−1)−1 and 2^(m−1)+1 cannot both occur. If the terminals share a neighbor, neither can occur. The theorem does not rule out a single unit adjustment when the terminals have disjoint neighborhoods.

## Proof outline

[Parity.lean](Parity.lean) treats an arbitrary fixed graph J of connections to impose. Count spanning subgraphs F of H for which F ∪ J is connected. Modulo two this count equals the number of two-colorings fixed to zero at a root, monochromatic on J and proper on H. To see this, first count pairs of F and rooted colorings constant on each component of F ∪ J. Connected configurations contribute one and disconnected configurations contribute an even number by flipping an unrooted component. For each coloring constant on J, the number of allowed F is a power of two with exponent the number of monochromatic H edges. If H ∪ J is connected, the rooted constraints admit at most one coloring.

With J empty this recovers the connected bipartite criterion in [Kao v0.2.0, Proposition 6](https://zenodo.org/records/24644056). With J the edge ab it computes the wired parity. Odd Y forces a proper coloring with a,b the same color when the output graph is connected. This proves the first case.

For the second case, take two assignments with odd connected counts. Both are connected, both admit proper two-colorings, and in both colorings a and b have opposite colors. The two graphs differ by a switch on the symmetric difference of their assignments. On an interior component the two colorings agree everywhere or disagree everywhere. Thus two private contacts of the same terminal connected in the interior cannot have different switch labels. This holds in both directions, so the two directed terms of [exchange_identity](Directed.lean) vanish. The connected counts are equal. The absence of a common neighbor follows from the opposite colors.

[OddExchange.lean](OddExchange.lean) contains the Lean statements odd_rigidity, spectrum_dichotomy, no_four, half_not_both and odd_excludes_common. See [the author-side axiom checks](parity-verification.txt) and [replay instructions](README.md#reproduction).
