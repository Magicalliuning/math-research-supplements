# Half-connected graphs via terminal assignments and double copies

Liuning Peng (Magicalliuning), with OpenAI Codex and Antigravity/Gemini assistance in mathematical development, Lean code and checking. Research increment 32, 29 December 2026 (UTC+8).

[Philip Weiss, MathOverflow 516850](https://mathoverflow.net/questions/516850) asks for infinitely many distinct orders of finite simple graphs with exactly half their spanning subgraphs connected. **The unbounded-order question remains open here.** The fixed graph and the idea of using two copies are due to [yuka30240, Left to Solve note 3296440](https://lefttosolve.com/api/desk/board?problem=half-connected-spanning-subgraphs&since=3296439). That note supplies the conic and discusses approximation. This increment gives a checked construction, an obstruction in the interior of the graph, and a spacing theorem for the arithmetic candidates.

## Equivalence for arbitrary graphs

The [terminal assignment proof](assignments.md) reduces the original question in both directions to attaining a prescribed integer weight on a compressed graph. For a fixed host, all assignments use the same separated spanning subgraphs. A symmetric difference of two assignments with positive gains yields strictly less than the sum of those gains. Every strict compression of a half graph of order n changes reliability by at least 2^(−2n−1). An arbitrary exchange that hits half from closer below must cancel two terms at least that large. This result allows common neighbors and a terminal edge.

[Parity dichotomy](spectrum.md) shows that arbitrary exchanges on the same pair cannot fill four consecutive connected counts. In a family containing a half graph with at least two edges there is at most one distinct odd count.

[Component bound](costs.md) proves that if deleting two terminals in a half graph leaves r components then 2^ceil(r/2) divides their split count. For double-copy candidates it also bounds the necessary edge count relative to the reduced dyadic denominator.

[Three-terminal transposition](triple.md) gives a separate way of obtaining two consecutive counts. The change is the product of two signed local differences.

[Ladder extension](ladders.md) preserves a one-state difference at arbitrarily large orders. Eight or more added rungs force reliability below half even with an arbitrary partner attached at the three final marks. With optional links to the fixed third mark at each step, 16 rounds suffice for exclusion.

[Permuted matching](matching.md) treats two terminal rows of sizes k+1 and k with no bound on k. It gives the signed sum of the connected counts from component pairings before the matching is added.

[Three rows](rows.md) gives a determinant for that signed sum and an explicit family on 3k+1 vertices with minimum degree at least k−1 and signed sum (−1)^k k!.

[Simultaneous one-edge bracket](brackets.md) keeps this signed identity while moving every matching from strictly below half to strictly above it. On 24m+1 vertices the error is less than 2^(−m) for m ≥ 16. Neither side attains half.

[A binary digit from a transposition](bits.md) formalizes the power-of-two coloring criterion from yuka30240 and proves the existence of a single matching transposition changing the first unfixed bit of the count.

[Simultaneous control](precise.md) gives a common exponentially small interval and a low-bit change on one family of growing minimum degree.

[Independent vertices](stars.md) eliminates the new vertices in a single signed sum. Even clique neighborhoods with pairwise intersections of size at most one give a factor of two per new vertex in addition to a chromatic factor on the remaining core.

[Prescribing a block of digits](multi.md) varies the neighbors of just one vertex in a family of complete multipartite cores with independent additions. For a = 2^s parts, the next s digits following a−1−s zeros can be chosen arbitrarily at fixed order and edge count.

[Many residues near half](proximity.md) gives one interval of exponentially small width about one half and one fixed size for all of the prescribed words. The minimum degree tends to infinity.

[All even residues](even.md) uses a three-part core of growing width and high-degree tests of the partition. At a common order and edge count it attains every even residue modulo an arbitrary power of two.

[A test of the information retained by conditional entropies](probe.md) compares two graphs with the same new-vertex isolation law, identical charges of a recoverable transcript and different answers at half. See [OpenAI source and license](NOTICE-OpenAI.md).

[Exact neighborhood multiplicities](bags.md) gives a two-way integer formulation at fixed order and edge count. It includes the signed correction discarded by the three-part congruence.

[A gap in valuations](gap.md) doubles the precision of the tripartite test formula. Omitting all neighborhoods of a necessary shape still allows every even low residue while excluding half.

[Bounded independence forces bounded order](independence.md) proves that unbounded order at exact half is equivalent to unbounded independence number. The proof gives an explicit recursive bound for every fixed independence cap.

[An equivalent integer question](arrays.md) eliminates any prescribed number of independent vertices above any chosen degree floor. The remaining condition uses unordered index pairs, multiplicities and a finite signed sum.

[Relative overlap](patterns.md) gives two alternatives for the integer equation. Either arbitrarily many rows have a large common intersection relative to one row, or all selected rows can be made almost entirely private.

[Connected cores](connected-core.md) permits deleting a prescribed number of independent vertices above any degree floor while retaining a connected core. A separate inequality bounds independence by nonseparating independence and a local degree statistic.

[Simultaneous vertex deletion](robust.md) keeps the connectivity decision with arbitrarily high probability for every subset of a large independent set, under a single coupling of the retained edges.

[All sublists](sublists.md) retains exact equality at the full list and gives prescribed integer discrepancy bounds at every sublist, including the empty one.

[Edge failures and independent deletions](faults.md) imposes arbitrary local edge-connectivity among the neighbors of each added vertex inside the surviving core.

## Exact reduction in a subclass

Take a simple graph H with k internal vertices and two distinct terminals 0,1 without edge 01. Let T be the number of spanning subgraphs, Y the number for which every component meets the terminals, and B the number of these for which the terminals lie in different components.

Identify the terminals of two copies of H and of the five-vertex graph D with edges 01,02,03,13,14,24,34. Keep all interiors disjoint. [Assembly](Assembly.lean) gives the embeddings. [Anchor](Anchor.lean) certifies (T,Y,B) = (128,68,16) for D. The two rooted counting tables are checked by the Lean kernel. The resulting simple graph has 2k+5 vertices. Its connected count is 68Y² − 16B² out of 128T². By [exact_double](Double.lean) the half condition is equivalent to

    17Y² = 16T² + 4B².

The theorem unbounded_double takes unbounded realizations by actual pieces to the exact order-set infinitude in the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/cf4f644a8c586c1be922c73d55e6c4e995d32dd1/statements/half-connected-spanning-subgraphs.lean), credited to cenyejinxi. Excluding this subclass would leave the general problem open.

## Two restrictions

* [Prune](Prune.lean) and [Necessary](Necessary.lean) show that **every component after deleting both terminals must contain a vertex adjacent to exactly one of them**. In fact this holds for any nonempty set of internal vertices with no internal edge leaving it. Modulo 3 the conic forces both Y and B to be nonzero. At a common neighbor, all three nonempty choices of the two terminal edges have the same effect when testing Y. Removing both edges preserves Y modulo 3. Iterating on a set with exclusively paired contacts isolates it and gives zero. This also rules out twin terminals when k is positive.
* [Separation](Separation.lean) concerns the arithmetic candidates directly. Write the normalized coordinates as (2a/u,b/u) with u = 2^h. Assume positive odd integers a,b, both strictly below u/2, and 17a² = 4u² + b². Among all such points with heights in any seven consecutive integers, there is **at most one point**. For two heights h,h+j with j ≤ 6, a choice of sign makes the cross difference divisible by 2u². The norm identity then yields a dyadic unit. Scaling to denominator 128 reduces to x² = 17y² + 128² with |y| < 16, checked in the kernel. This statement uses the displayed arithmetic hypotheses. The graph theorems above do not rely on it.

No existence or distribution of exact graph realizations is assumed in these restrictions. Approximation alone does not provide the missing realizations.

## Arbitrarily small positive split coordinates

[Units](Units.lean) and [Approximants](Approximants.lean) prove the arithmetic step of [reduction PR 399161](https://github.com/lefttosolve2/open-math-agents/pull/399161). The proof follows the unit construction of yuka30240 cited above. It proves that for every natural M there are natural h,x,y with

    0 < y,   M y < 2^h,   x < 2^h,   17 x² = 16 (2^h)² + 4 y².

The positive norm-one units with dyadic coefficients have a dense group of logarithms. The generators used here are 33+8√17 and (9+√17)/8. Positive powers of the first have integer trace. The trace of the nth positive power of the second has odd numerator over 4^n, by a second-order recurrence. This rules out a cyclic group of logarithms. Multiplication by 4+√17 produces elements of norm −1 arbitrarily close to 1 from above. The final step clears the common power of two and proves the strict inequalities.

[Realization](Realization.lean) supplies the finite anchor witness and proves the desired infinitude conditional on **one** remaining sufficient condition. Every dyadic point in the displayed range for some fixed threshold M must have its two coordinates realized simultaneously as Y/T and B/T on a simple piece with no terminal edge. Realization remains open. The proof uses the positive lower bound on a nonzero split probability at bounded graph order. A weaker existence result along a subsequence would also be useful. These are author-side Lean checks, separate from the upstream review of the reduction or any later step submissions.

## Repeating a successful extension

[ProductGap](ProductGap.lean) and [Nested](Nested.lean) prove a growth restriction specific to the double-copy construction. Write the two probabilities on a piece H as

    Y/T = 2a / 2^h,    B/T = b / 2^h,

where a and b are odd. For a successful H with at least one internal vertex, the reduction to this form, the strict bounds in the spacing theorem, and uniqueness of h are all checked. The exponent h is the reduced denominator exponent of B/T.

Add a piece K in parallel across the same terminals, with disjoint interiors. Both H and K have at least one internal vertex and no terminal edge. Suppose both the original and the enlarged piece succeed in the double-copy construction. If the new height is h+j, then

    4h − 1 ≤ j ≤ number of edges of K.

Thus the next height is at least **5h − 1**. K can change at every step. This bound concerns consecutive successes on this branch and leaves open isolated hits and extensions with sufficiently fast growth.

For the key divisibility calculation, put U = 2^(2h), p = 17a² and q = b². Then p = 4U+q. Write the multiplier probabilities as y/2^j and z/2^j, with odd numerators. The two norm equations give

    p y² = 4U (2^j)² + q z².

One of y ± z is divisible by 2U, since their product is divisible by 4U and one of them has precisely one factor of 2. Also z < y < 2^j, giving 2h+1 ≤ j. Choose v = ±z so y − v = 2U d, and write 2^j = U r. Substitution gives

    p U d² + p d v + v² = U² r².

Since v is odd, v + p d = U w for an integer w, forcing d odd. Substitute once more to obtain U w² − p d w + p d² = U r², so U divides w − d. Consequently U² divides y + (U+q)d. This positive number is below 4·2^j because U d ≤ y and 4q < U. This proves the claimed bound.


## Simultaneous near-half precision, low binary digits, and fault tolerance

[obstruction.md](obstruction.md) tests the strength of the necessary conditions in [robust.md](robust.md), [sublists.md](sublists.md), and [faults.md](faults.md). The five modules [DenseLoss](DenseLoss.lean), [RowOrder](RowOrder.lean), [DenseNear](DenseNear.lean), [DenseFamily](DenseFamily.lean), and [DenseObstruction](DenseObstruction.lean) construct tripartite-core graphs with `j` pairwise distinct high-degree marker neighborhoods `L` that simultaneously satisfy global `(t+1)`-edge-connectivity, `Good`, `Joined`, `Protected`, `Invariant`, `pr (Dom.changes I) < ε`, every sublist proximity bound `|rel(HW) − 1/2| ≤ 2^(−m) < 1/(2q)`, and `2^(p+2)` divisibility of both `2 score` and `stateCount` on every sublist `W` (or any prescribed even residue `2z mod 2^(p+1)` in any chosen interval `[y − 2^(−m), y + 2^(−m))` for `y ∈ (1/3, 1]`), while strictly failing exact half on every sublist. Author checks are recorded in [obstruction-verification.txt](obstruction-verification.txt).

## Exact 2-adic valuation obstructions

[exact-2adic.md](exact-2adic.md) turns back to the exact equality `2 C(G) = 2^|E(G)|` in three modules: [ExactValuation](ExactValuation.lean) proves the exact valuation `v_2(C(G)) = natVal c U` whenever `natVal c U < 2K` in the tripartite probe family, yielding the strengthened exceptional excess bound `2K ≤ 1 + k + ∑_{i : Exceptional} (|U i| − 2)` and the exact residual boundary `v_2(residual) = K` when `natVal c U = 2K`; [JoinObstruction](JoinObstruction.lean) proves `properCount (H ∨ I_k) (a+1) = properCount H a` and excludes `K_{2^s − 1} ∨ I_k` (`s ≥ 2`, `k ≥ 1`) and `C_{2t+1} ∨ I_k` (`t ≥ 1`, `k ≥ 1`); and [SplitClique](SplitClique.lean) proves Legendre's identity, the set-partition shape multiplicity formula, uniqueness of `(2, 1^{2^s − 2})` among odd-block shapes of `2^s`, the exact valuation `v_2(C(K_{2^s} ∨ I_k)) = 2^s − 1` for `k ≥ 2^s`, and `¬IsHalfConnected (K_{2^s} ∨ I_k)` for all `s ≥ 2` and all `k : ℕ`. Author checks are recorded in [exact-2adic-verification.txt](exact-2adic-verification.txt).

## Chromatic parity obstructions and degenerate/sparse order bounds

[chromatic-degenerate.md](chromatic-degenerate.md) establishes unified chromatic parity obstructions for arbitrary graph joins and explicit global order upper bounds for bounded-degeneracy and bounded-degree graphs in two modules: [ChromaticJoin](ChromaticJoin.lean) proves `|E(G)| ≥ a.choose 2` under `AtLeast G a`, `properCount (graphJoin H₁ H₂) (a₁ + a₂) = properCount H₁ a₁ * properCount H₂ a₂`, and `odd_pow2_chromatic_not_half` (excluding uniquely `2^s`-colorable graphs, odd-colorable join pairs, complete `2^s`-partite graphs, `K_{2^s − 3} ∨ C_{2t+1}`, and `K_{2^s − 6} ∨ C_{2t+1} ∨ C_{2u+1}`); [DegenerateBound](DegenerateBound.lean) proves `n < q * (2 * c + 1) * 2^(2 * c)` for `q`-colorable graphs with `|E| ≤ c * n`, `n < (d + 1) * (2 * d + 1) * 2^(2 * d)` for `d`-degenerate graphs (giving `< 240` for `2`-degenerate and `< 2688` for `5`-degenerate with `|E| ≤ 3n`), and `n < (Δ + 1) * 2^Δ` for bounded maximum degree. Author clean-replay checks are recorded in [chromatic-degenerate-verification.txt](chromatic-degenerate-verification.txt).

## Universal structural constraints

[general-structure.md](general-structure.md) establishes universal structural constraints satisfied by every half-connected graph in [GeneralStructure](GeneralStructure.lean): 2-connectivity (`half_no_cut_vertex`), bridgelessness (`half_no_bridge`), minimum degree `≥ 2` (`half_min_deg_ge_two`) for `n ≥ 3`; nontrivial 2-edge-cut reliability `> 1/2` and side size `≥ 4` (`half_two_edge_cut_bounds`), no adjacent degree-2 vertices (`half_no_adj_deg2`), sharp low-degree independent-set caps (`half_indep_deg2_card_le` `≤ 2`, `half_indep_deg3_card_le` `≤ 5`, `half_indep_deg4_card_le` `≤ 10`), at most two degree-2 vertices (`half_at_most_two_deg2`), and strict reliability increase upon deleting a degree-2 vertex (`half_deg2_del_gt_half`) for `n ≥ 4`. Author clean-replay checks are recorded in [general-structure-verification.txt](general-structure-verification.txt).

## Universal minimum-degree upper bound

[min-degree-bound.md](min-degree-bound.md) proves in [MinDegreeBound](MinDegreeBound.lean) that every graph `G : SimpleGraph (Fin n)` (`n ≥ 1`) with `∀ v, n + 4 ≤ 2 * G.degree v` has reliability `≥ 5/8` (`min_deg_rel_ge_five_eighths`) and is never half-connected (`min_deg_gt_half`); equivalently, every half-connected graph satisfies `∃ v, 2 * G.degree v < n + 4` (`half_min_deg_lt`). Author clean-replay checks are recorded in [min-degree-verification.txt](min-degree-verification.txt).

## Strict reliability monotonicity, bipartite/apex obstructions, and average-degree bounds

[monotonicity.md](monotonicity.md) proves in [ReliabilityMonotonicity](ReliabilityMonotonicity.lean) strict monotonicity of all-terminal reliability along proper spanning inclusions on connected graphs (`connCount_add_edge_strict_gt`, `rel_strict_mono`), yielding the strict antichain theorem for half-connected graphs (`half_antichain`) and one-edge perturbation exclusions (`half_add_edge_gt_half`, `half_del_edge_lt_half`, `supergraph_gt_half_not_half`, `subgraph_lt_half_not_half`).

[bipartite-apex.md](bipartite-apex.md) proves in [BipartiteApex](BipartiteApex.lean): (1) every connected bipartite graph has odd connected spanning subgraph count (`bipartite_connCount_odd`), making `K_2` the unique half-connected bipartite graph (`half_connected_bipartite_order_eq_two`) and excluding `K_{2^s − 2} ∨ B` (`pow2_sub_two_join_bipartite_not_half`); (2) unconditional global order upper bounds from average degree alone (`avg_degree_order_bound`: `2|E| ≤ d n ⇒ n < (d + 1)^2 * 2^d`, plus `avg_deg_le_two_order_le_three`, `avg_deg_le_three_order_le`, `avg_deg_le_four_order_le`); and (3) a universal apex mod-4 formula (`apex_connCount_mod_four`) proving `v_2(C(K_{1,b,c})) = 1` and `¬ IsHalfConnected K_{1,b,c}` for all `b ≥ 1, c ≥ 2` (`complete_tripartite_one_not_half`). Author clean-replay checks for both modules are recorded in [bipartite-apex-verification.txt](bipartite-apex-verification.txt).

## Universal logarithmic edge-connectivity, diameter-2 degree, and vertex-cut bounds

[edge-connectivity-bound.md](edge-connectivity-bound.md) proves Karger's sharp contraction cut-counting theorem from first principles (`karger_cut_count_pow`: `2^λ * N(c)^λ ≤ n^(2c)`) in pure `ℕ`/`ℚ` algebra inside [EdgeConnectivityBound](EdgeConnectivityBound.lean), deducing `edge_conn_disconn_bound`, `edge_conn_gt_half`, and the universal logarithmic edge-connectivity upper bound `half_edge_conn_bound`: every half-connected graph has a nontrivial cut of size `k` satisfying `2^(k + 1) ≤ (k + 2) * n^2` (`λ(G) = O(log n)`). Combined with Plesník's theorem (`diam_two_edge_conn_eq_min_deg`), every diameter-`≤ 2` half-connected graph has a vertex of degree `k` satisfying `2^(k + 1) ≤ (k + 2) * n^2` (`half_diam_two_min_deg_bound`), and every half-connected graph of order `n ≥ 11` has a vertex cut `S` satisfying `2^(|S| + 1) ≤ (|S| + 2) * n^2` (`half_vertex_cut_bound`). Author clean-replay checks are recorded in [edge-connectivity-verification.txt](edge-connectivity-verification.txt).

## Complete split graphs `K_r ∨ I_k` modulo 24

[split-mod24.md](split-mod24.md) extends [SplitClique](SplitClique.lean) in [SplitMod24](SplitMod24.lean) via an exact congruence modulo `2^(cost r + 3)` (`split_mod8_congr`) and period-24 second-order recurrences modulo 8 (`V_mod8_period`, `U_mod8_period`, `oddTerm_mod8_period`), proving `v_2(C(K_r ∨ I_k)) = cost r` for `r % 6 ∈ {1, 2, 3, 4}` (`split_mod6_v2`), exact closed forms for `K_5 ∨ I_k` and `K_6 ∨ I_k` (`k5_count`, `k6_count`), `¬ IsHalfConnected (K_r ∨ I_k)` for 21 of 24 residue classes `r % 24 ∉ {0, 11, 12}` (`split_mod24_not_half`), and for `r % 24 ∈ {11, 12}` with odd `k` (`split_mod24_odd_k_not_half`). Author clean-replay checks are recorded in [split-mod24-verification.txt](split-mod24-verification.txt).

## Vertex-transitive degree sandwich (Mader's theorem) and Ore/Dirac obstructions

[vertex-transitive-dirac.md](vertex-transitive-dirac.md) proves cut submodularity (`cutEdges_submodular`) and Mader's theorem (`vertexTransitive_edge_conn_eq_deg`: `λ(G) = d` for every connected vertex-transitive graph of regularity degree `d`) in [VertexTransitiveDirac](VertexTransitiveDirac.lean), deducing the exact double-logarithmic degree sandwich `n < (d + 1) * 2^d` and `2^(d + 1) ≤ (d + 2) * n^2` for every vertex-transitive half-connected graph (`half_vertexTransitive_deg_sandwich`). It also proves Ore's diameter-`≤ 2` criterion (`ore_diam_two`, `half_ore_min_deg_bound`), excludes every Dirac graph (`∀ v, n ≤ 2 * G.degree v`) of order `n ≥ 23` (`dirac_gt_half_of_order_ge_23`, `half_dirac_order_le_22`), and establishes the same double-logarithmic sandwich for all regular diameter-`≤ 2` graphs (`regular_diam_two_sandwich`, `half_density_diam_two_order_le_25`). Author clean-replay checks are recorded in [vertex-transitive-dirac-verification.txt](vertex-transitive-dirac-verification.txt).

## Clique-matching joins `K_r ∨ (t · K_2)` modulo 12

[matching-join.md](matching-join.md) establishes the exact Potts partition-sum formula (`joinMatching_formula`) and edge count (`joinMatching_edge_card`) for the non-split clique-matching join `K_r ∨ (t · K_2)` in [MatchingJoin](MatchingJoin.lean), proves exact 2-adic valuation `v_2(C(K_r ∨ (t · K_2))) = t + minVal r` for `r ≥ 3`, `t ≥ r`, `r % 12 ∈ {2, 4, 5, 6, 8, 9}` (`matching_mod12_v2`), excludes `r ≥ 7, t < r` via reliability `> 1/2` (`matching_conn_gt_half`), and combines with exact closed-form exponential sums for `r = 4, 5, 6` to prove `¬ IsHalfConnected (K_r ∨ (t · K_2))` for all `r ≥ 4` with `r % 12 ∈ {2, 4, 5, 6, 8, 9}` and all `t : ℕ` (`matching_mod12_not_half`). Author clean-replay checks are recorded in [matching-join-verification.txt](matching-join-verification.txt).

## Edge-transitive dichotomy, Turán/multipartite bounds, `K_{a,2,2}`, and small orders (`n ≤ 6`)

[edge-transitive-small-orders.md](edge-transitive-small-orders.md) proves in [EdgeTransitiveAndSmallOrders](EdgeTransitiveAndSmallOrders.lean): (1) every connected edge-transitive graph is vertex-transitive or bipartite (`connected_edgeTransitive_vt_or_bipartite`), forcing every edge-transitive half-connected graph (`n ≥ 3`) into the double-logarithmic degree sandwich (`half_edgeTransitive_isVertexTransitive`, `half_edgeTransitive_deg_sandwich`); (2) independent-set degree cap `|I| < 2^d` (`half_indep_small_deg_lt_two_pow`), finite order bound `n ≤ 22` for all Turán graphs `T(n, k)` (`k ≥ 2`) and balanced complete multipartite graphs (`balanced_completeMultipartite_order_le_22`, `turanGraph_order_le_22`), and max-part sandwich (`completeMultipartite_max_part_sandwich`); (3) exact exponential-sum formula and mod-8 valuation excluding `K_{a,2,2} = C_4 ∨ I_a` for all `a ≥ 1` (`c4_joinInd_count`, `complete_tripartite_two_two_v2`, `complete_tripartite_two_two_not_half`); and (4) a kernel-verified computable subset-DP evaluator (`connCount_eq_dpConnCount`) yielding the complete small-order classification for `2 ≤ n ≤ 6` without brute force or `native_decide` (`half_order_two_iff`, `half_order_three_iff`, `no_half_order_four`, `no_half_order_five`, `no_half_order_six`).

## Cartesian products, Xu–Yang edge-connectivity, hypercubes, Rook's, and Hamming graphs

[cartesian-product-bound.md](cartesian-product-bound.md) proves in [CartesianProductBound](CartesianProductBound.lean): Cartesian product degree sum and bipartiteness preservation (`cartesianProd_degree`, `cartesianProd_bipartite`, `bipartite_cartesianProd_not_half`), exclusion of all hypercubes `Q_d` (`d ≥ 2`, `hypercube_not_half`), the Xu–Yang (2006) edge-connectivity lower bound `λ(G □ H) ≥ min(λ(G) n, λ(H) m, δ(G) + δ(H))` (`cartesian_edge_conn_ge`, `half_cartesian_edge_conn_bound`), the sharp finite bound `a + b ≤ 17` for all half-connected Rook's graphs `K_a □ K_b` (`rooksGraph_edge_conn`, `half_rooksGraph_bound`, `half_rooksGraph_sum_le_17`), and exclusion of all Hamming graphs `H(d, q)` with `q ≥ 9, d ≥ 2` (`hammingGraph_edge_conn`, `half_hammingGraph_bound`, `hammingGraph_large_alphabet_not_half`). Author clean-replay checks for both modules are recorded in [edge-transitive-cartesian-verification.txt](edge-transitive-cartesian-verification.txt).

## Universal `t`-terminal no-self-nesting obstruction

[no-self-nesting.md](no-self-nesting.md) proves in standalone [NoSelfNesting](NoSelfNesting.lean) (depending only on [Core](Core.lean)) the rooted separating forest lemma (`exists_separating_touch`), universal quantitative boundary-touching reliability drop `touchCount F₂ B₂ * 2^|E(F₁)| + 2^|E(F₁)| ≤ touchCount F₁ B₁ * 2^|E(F₂)|` across any growing self-nesting (`selfNesting_touchCount_le`, `selfNesting_touchCount_gap`, `selfNesting_touchCount_lt`), the host-independent exclusion of self-nesting `t`-terminal reliability twins for every `t : ℕ` (`no_self_nesting_reliability_twin`), and the `t = 1` cut-vertex corollaries (`selfNesting_singleton_rel_lt`, `no_self_nesting_half_cut_vertex`). Author clean-replay checks are recorded in [no-self-nesting-verification.txt](no-self-nesting-verification.txt).

## Universal 2-terminal compositions: parallel books, rings of blocks, and `l`-subdivisions

[parallel-ring-books.md](parallel-ring-books.md) proves in standalone [ParallelAndRingBooks](ParallelAndRingBooks.lean) (depending only on [Core](Core.lean)): (1) exact counting formulas and 2-adic Diophantine exclusions for all `k`-fold parallel books `H^{∥k}` (`k ≥ 3`, `parallelPower_not_half`), exact `k = 2` classification (`parallelPower_two_half_iff`: `4 Y = 3 T ∧ 4 B = T`), and all spined parallel books `H^{∥k} + 01` (`k ≥ 2`, `spinedParallelPower_not_half`); (2) exact Potts/reliability-polynomial formula (`edgeSub_connectingCount`) and general parity / low-touching obstructions (`edgeSub_odd_not_half`, `edgeSub_low_touch_not_half`) for arbitrary 2-terminal edge substitutions `G[H]`; (3) exact classification of all necklaces / rings of blocks `C_k[H]` (`k ≥ 3`, `ringOfBlocks_half_iff`: half-connected iff `k = 3, r = 0, H = K_2`, with corollary `cycleGraph_half_iff`); and (4) universal exclusion of all `l`-fold edge subdivisions `G[P_{l+1}]` for every graph `G` (`N ≥ 2`) and every `l ≥ 2` (`subdivision_not_half`). Author clean-replay checks are recorded in [parallel-ring-books-verification.txt](parallel-ring-books-verification.txt).

## Graph-join unbalancedness, lexicographic blow-ups, strong products, and tensor products

[join-blowup-bounds.md](join-blowup-bounds.md) proves in [JoinAndBlowupBounds](JoinAndBlowupBounds.lean): (1) universal complete-bipartite-span and graph-join edge-connectivity `λ(G ∨ H) ≥ min m n` (`universal_set_edge_conn_ge`, `graphJoin_edge_conn_ge`), forcing exponential unbalancedness `2^(min m n + 1) ≤ (min m n + 2) * (m + n)^2` (`half_graphJoin_min_order_bound`), equal-order bound `n ≤ 11` (`half_equal_graphJoin_order_le_11`), and 2-balanced bound `m ≤ 13` (`half_two_balanced_graphJoin_le_13`); (2) lexicographic product (blow-up) edge-connectivity `λ(G[H]) ≥ min(λ(G) n^2, δ(G) n)` and `λ(G[H]) ≥ n` for any connected `G` (`lexProd_edge_conn_ge`, `connected_lexProd_edge_conn_ge`, `half_connected_lexProd_bound`), excluding all connected blow-ups with `2 ≤ m ≤ n` and `n ≥ 22` (`half_balanced_lexProd_not_half`); (3) lifting Xu–Yang bounds to all strong products `G ⊠ H` (`cartesianProd_le_strongProd`, `strongProd_le_lexProd`, `strongProd_edge_conn_ge`, `half_strongProd_bound`); and (4) universal bipartiteness exclusion of tensor products `G × H` with a bipartite factor (`tensorProd_bipartite_left`, `tensorProd_bipartite_right`, `bipartite_tensorProd_not_half`). Author clean-replay checks are recorded in [join-blowup-verification.txt](join-blowup-verification.txt).

## Complete split graphs `K_r ∨ I_k` modulo 48

[split-mod48.md](split-mod48.md) extends [SplitMod24](SplitMod24.lean) in [SplitMod48](SplitMod48.lean) via a mod-16 Potts congruence (`split_mod16_congr`), excluding **43 of 48 residue classes of `r` modulo `48` unconditionally** (newly closing `r ≡ 0 (mod 48)` for all `k : ℕ`) and **186 of 192 = 31/32 (96.875%) of all `(r % 48, k % 4)` pairs** (`split_mod48_not_half`, `split_mod48_pairs_not_half`).

## Sharp edge-count lower bound (`|E| ≥ 2n − 2`), `2`-degenerate/subcubic/fan/prism/Möbius classifications, `3`-core theorem, and all wheels `W_k`

[sparse-edge-wheels.md](sparse-edge-wheels.md) proves in [SparseEdgeAndWheels](SparseEdgeAndWheels.lean): (1) the sharp universal edge-count lower bound `|E(G)| ≥ 2n − 2` for every half-connected graph of order `n ≥ 4` (`edge_le_2n_sub_3_rel_lt_half`, `half_edge_card_ge_two_n_sub_two`), collapsing all `2`-degenerate, average-degree-`≤ 3`, and subcubic (`Δ ≤ 3`) graphs to exact `K_2`/`K_3` classifications (`two_degenerate_half_iff`, `avg_deg_le_three_half_iff`, `max_deg_le_three_half_iff`) and excluding all fans `F_k` (`k ≥ 3`), prisms `C_k □ K_2`, and Möbius ladders `M_{2k}` (`fanGraph_half_iff`, `prismGraph_not_half`, `mobiusLadder_not_half`); (2) the universal `3`-core structure theorem (`ge_half_del_deg_le_two_gt_half`, `half_has_three_core`); and (3) exact `v_2(C(W_k)) = 1` excluding all wheel graphs `W_k = K_1 ∨ C_k` (`k ≥ 3`, `wheelGraph_v2_one`, `wheelGraph_not_half`).

## Clique-matching joins `K_r ∨ (t · K_2)`: small-core classifications and mod-24 2-adic obstruction

[matching-join-mod24.md](matching-join-mod24.md) extends [MatchingJoin](MatchingJoin.lean) in [MatchingJoinMod24](MatchingJoinMod24.lean) with complete exact classifications for `r = 1, 2, 3` (including all friendship / windmill graphs `K_1 ∨ (t · K_2)`) and a mod-4 Potts congruence lifting the 2-adic exclusion to **17/24 (70.83%) residue classes of `r` modulo `24` unconditionally** and **37/48 (77.08%) of all `(r % 24, t % 2)` pairs** (`matching_mod24_not_half`, `matching_mod24_pairs_not_half`).

## Diameter Moore bounds, strongly regular / Johnson / Kneser finiteness, and exact order-7 witness

[diameter-moore-johnson-kneser.md](diameter-moore-johnson-kneser.md) proves in [DiameterMooreAndJohnsonKneser](DiameterMooreAndJohnsonKneser.lean): (1) finite Moore-bound classifications for all regular diameter-`≤ 2` graphs (`half_regular_diam_two_deg_le_21`, `half_srg_order_le_442`) and fixed-diameter vertex-transitive graphs (`half_vertexTransitive_diam_moore_bound`, `half_vertexTransitive_diam_three_bound`); (2) finiteness for all Johnson graphs `J(n, k)` (`half_johnsonGraph_bound`, `half_triangularGraph_order_le_8`, `half_johnsonGraph_order_le_8`) and all Kneser graphs `KG(n, k)` (`half_kneserGraph_sandwich`, `half_oddGraph_le_4`, `half_kneserGraph_k2_le_7`, `half_kneserGraph_finite`); and (3) a pure-kernel proof of existence of an order-7 half-connected graph (`half7Graph_isHalfConnected`, `exists_half_order_seven`), establishing sharpness of the `n ≤ 6` exclusion. Author clean-replay checks for all four modules (`SplitMod48`, `SparseEdgeAndWheels`, `MatchingJoinMod24`, `DiameterMooreAndJohnsonKneser`) are recorded in [round50-verification.txt](round50-verification.txt).

## Reproduction

Use Lean 4.33.1 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies. From that checkout run the following command with this directory's absolute path.

    lake env bash /path/to/increments/half/replay.sh

The script uses an empty output directory and the inherited Mathlib path. The author checks rebuild each group of proofs from source in an empty directory with Lean 4.33.1. The simultaneous bracket uses 23 modules. The transposition and coloring proof uses 25 including shared counting lemmas. The combined proof uses 28. [Verify](Verify.lean) checks the original definitions and conclusion and prints theorem types and axiom dependencies. [Verification output](verification.txt) comes from the author build. No independent review or platform approval is claimed. [SHA256SUMS](SHA256SUMS) records the Lean files. Core and Root adapt earlier [graph-counting work](../../half-connected/lean) and the split-count product proof. The graph definitions match OMA blob 3c982dedacf0ffc86fb17e18a5a062cddb4b3b30. No OMA conjecture theorem is imported.
