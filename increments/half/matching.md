# Permuting a matching of arbitrary width

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in the mathematics, Lean code and testing. This gives an exact signed sum for the [half-connected spanning subgraph question](https://mathoverflow.net/questions/516850). It permits the boundary size to grow. The existence of graphs of unbounded order with exactly half of all spanning subgraphs connected remains open here.

## Formula

Let H be a finite simple graph with ordered lists of distinct vertices A₀,…,Aₖ and B₁,…,Bₖ, with k positive. The rows are disjoint and H has no edges between them. Edges inside either row and all remaining vertices and edges are unrestricted. For a permutation π on 0,…,k add the k edges A_{π(j)}Bⱼ for j = 1,…,k, obtaining Hπ. Let C denote the connected spanning subgraph count.

For each permutation τ count the spanning states of H with the following properties.

* Every component contains **exactly one** A vertex.
* Bⱼ belongs to the component of A_{τ(j)} for every positive j.

Write w(τ) for this count. Components can contain cycles. The value τ(0) is determined by the unused A label. The identity in [alternating_formula](Alternating.lean) is

    ∑π sign(π) C(Hπ) = (−1)^k k! ∑τ sign(τ) w(τ).

Each Hπ has 2^k times as many spanning states as H. The theorem [centered](VerifyMatching.lean) allows replacing C(Hπ) by its deviation from any fixed integer, in particular the target 2^(k−1) · 2^m for m edges in H. For k=1 this is a difference of two actual graph counts. For k>1 it is a sum with signs. A small signed sum by itself gives no approximation guarantee for an individual graph.

## Cancellation and the surviving cycle

[EdgeBundle](EdgeBundle.lean) counts subsets of the matching edges independently of the state of H. If a matching edge is omitted, swap its position with the unused slot 0. This keeps all selected edges and reverses the sign.

Fix an old state with all new edges now required. Two connected A labels or two connected B labels allow a sign-reversing transposition preserving connectivity. If the B labels are separated and one B component misses every A, move its single external connection to the unused position. The component only attaches at one edge, so this move also preserves connectivity. An old component missing both rows prevents connectivity. These cases are formalized in [MatchCancel](MatchCancel.lean).

The remaining states define a unique τ. Projecting onto the A components gives the arcs of π⁻¹τ with the arc from position 0 omitted. The result is connected exactly for a single cycle through all k+1 labels, by [cycle_test](MatchingFrame.lean). For fixed τ there are k! such π, all of sign (−1)^k sign(τ). See [SignSum](SignSum.lean). [Lean output](matching-verification.txt) includes the types, standard axiom checks and author-side build hashes. See [reproduction](README.md#reproduction).

## Related work and scope

Partition-based reliability splitting is classical, including [Splitting Formulas for Computing Connectedness Probability of Undirected Graphs](https://doi.org/10.1080/02331939008843545). Permutation characters appear in the Potts transfer methods of [Richard and Jacobsen](https://doi.org/10.1016/j.nuclphysb.2006.05.027) and [Biggs](https://doi.org/10.1007/s10801-010-0220-1). [Kenyon and Wilson](https://arxiv.org/abs/math/0608422) study boundary partitions in spanning forests. This proof permits unrestricted connected components and directly counts the spanning states of ordinary simple graphs. Earlier work on changing missing matchings in dense cores also motivated the calculation. No priority claim is made for the underlying methods or formula.
