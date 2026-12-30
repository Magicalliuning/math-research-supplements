# The corner cases of the order-nine Delacorte maximum

Liuning Peng (@Magicalliuning), with AI assistance from Codex. Some inputs are the author's earlier joint work with Antigravity. This directory records Lean 4.33.1 proofs. All positions are zero-based and printed labels run from 1 to 81. In Lean the arguments to a layout are one less than the printed labels.

[ThreeCorners.lean](ThreeCorners.lean) proves that the [original maximum](https://oeis.org/A261177) is at most 298,864 if and only if all completions of these three frames are at most 298,864.

| Label 60 | Label 72 | Label 80 |
|---|---|---|
| (0,0) | (0,8) | (8,0) |
| (0,0) | (0,8) | (8,8) |
| (0,0) | (8,8) | (0,8) |

For the two remaining non-corner families, [the earlier necessary conditions](../axis/West.lean) reduce a putative improvement to two choices for 24 and three ordered triples of locations for 30, 40 and 48. The [two-stage proof tables](../a9-h3-closure) already cover those twelve cases. The theorem here composes them with the preceding exclusions. The earlier terminal closure does not on its own cover every case of the adjacent-corner hypothesis of [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.lean).

This leaves the universal bound on each of the three rows to be proved. [Cameron-Lyons](https://github.com/Cameron-Lyons/open-math-agents/tree/34f2145eb9a5acdd3ec5b23360c9be038f4aa74b/supplements/delacorte-max-a261177/order-9) reported a computer-assisted proof of the unrestricted value. The search tree in that proof was executed in C++. The formal proof here does not depend on that search.

For reproduction, use this repository's adjacent `qa`, `radial`, `axis` and related proof directories in a prepared Lean 4.33.1 / Mathlib environment. Run `lake env python3 replay.py /path/to/open-math-agents ThreeCorners` from this directory. The upstream checkout used for the problem statement is `6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2`. The script compiles dependencies in a fresh temporary folder. Appending `--kernel-all` also replays each dependency. The open upstream declaration is never used as a proof. See [the local axiom and replay results](verification.txt).

## Equal scores outside the symmetry orbit

[TenTie.lean](TenTie.lean) gives two order-ten boards scoring **593,378**. Starting from the [contest witness in R1](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.lean), exchange only the printed primes 17 and 41. Every composite retains its location.

No fixed pair of label and site permutations that preserves the score of *every* board takes the first board to the second. The [divisor profile criterion](../axis/Profiles.lean) forces any such relabeling to fix 17 and 60. Their squared distance changes from 72 to 74, whereas the site permutation must be an isometry. The proof checks the two scores directly, with no assumption of an order-ten upper bound. See [the independent computer-assisted upper bound by Cameron-Lyons](https://github.com/Cameron-Lyons/open-math-agents/tree/62a1ff51db456fb08779044424b744bad2c095d3/supplements/delacorte-max-a261177/order-10) for the separate extremal question.

## Three corner labels are necessary on the unnormalized board

[Transfer.lean](Transfer.lean) tracks the actual grid isometry, using the [simultaneous symmetry theorem](../../qa/Grid.lean). For **every** order-nine board scoring strictly more than 298,864, the printed labels 60, 72 and 80 occupy corners. This is a statement about the board before normalization. A corner is exactly a cell with another cell at squared distance 128, so the property transfers in both directions. This argument alone does not exclude a tie with label 80 off a corner.

[CornerCases.lean](CornerCases.lean) discharges the first hypothesis of [the further split in PR 407672](https://github.com/lefttosolve2/open-math-agents/pull/407672), under the exact proposed Lean type. The remaining upper-bound assertion is equivalent to the conjunction of its H2 and H3 and the [24 ordered placements from the diagonal reduction](../a9-h4r2-core). The H2 and H3 assertions have **not** been assumed true. This local composition does not constitute upstream acceptance.

For this optional check, use the [exact reduction file](https://github.com/Magicalliuning/open-math-agents/blob/db11735caad1a4235bc768d444a0bc44c6025b71/reductions/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H4.R1.lean) with Git blob ID `4e545506480d212627949fde87739cd62b620745`. Until the file is on upstream main, pass the containing folder via `--extra` when replaying `CornerCases`. The remaining imports are from the earlier supplements and [damred's upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.lean).

## Equal quotients and exchange of all multiples

[EugeneDraitsev's note 3166224](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3166223) describes sorting prime families for a range of large primes. The [arithmetic proof](PrimeExchange.lean) works for arbitrary N and primes p < q with the same quotient k = ⌊N/p⌋ = ⌊N/q⌋. The quotient automatically satisfies k < p. Swapping the labels ip and iq simultaneously for 1 ≤ i ≤ k is an involution. It fixes the other labels.

[BoardCost.lean](BoardCost.lean) and [PrimeOrder.lean](PrimeOrder.lean) connect this involution to the original natural score. For prime p let E(p) be the ordered sum of squared distances among its multiples, weighted by the gcd of their quotients. Twice the gain from the swap equals (q−p)(E(p)−E(q)). A best board can therefore be taken with E nondecreasing within each quotient class. Among ties put the prime labels in increasing order of seat. The reduction applies to every side and to any family invariant under these exchanges. Unlike a simultaneous symmetry, the exchange can increase the score.

[Completion.lean](Completion.lean) proves the complementary-slackness test for an entire fixed-composite family. It also gives an edge loss bound from one column of return costs. See [Cameron-Lyons' assignment method](https://github.com/Cameron-Lyons/open-math-agents/tree/34f2145eb9a5acdd3ec5b23360c9be038f4aa74b/supplements/delacorte-max-a261177/order-9) for the related return-path argument.

## A strict gap between independent and joint penalties

[Prefix.lean](Prefix.lean) proves both directions of the integer potential test for sequences of choices whose accumulated sum incurs costs at several steps. One can use an intermediate sum again when a larger divisor class contains the smaller one. This is related to the nested parity classes in [Cameron-Lyons' assignment implementation](https://github.com/Cameron-Lyons/open-math-agents/blob/27c99fe64c166253d922feba1ef222e762385da2/supplements/delacorte-max-a261177/Assign.cpp).

[NestedGap.lean](NestedGap.lean) exhibits eight actual 5 × 5 boards. Only the two penalties for divisors 8 and 4 are being compared. The minimum of their sum is **8**, yet separate lower bounds with arbitrary real-valued individual price transfers on the two shared choices can sum to at most **0**. For divisor 8, opposite settings of the two Boolean choices give zero. For divisor 4, equal settings with an appropriate third choice give zero. Averaging these pairs cancels every additive transfer. This is a strict gap for that relaxation, not a bound on the entire order-five maximum.

## One reference placement and one integer inequality

[OneAnchor.lean](OneAnchor.lean) reduces the order-nine upper bound to testing a single reference placement. Put 60 at (0,0), 72 at (0,8), 80 at (8,0). These are placeholders for three roles. The inequality evaluates **all six assignments** of the three labels to the three corners.

For each marked label i, sum over the other 78 labels x. Define Rᵢ as the sum of gcd(i,x) times 4 minus the row of x, with the subtraction inside each product. Define Cᵢ analogously for columns. Let B be the ordered contribution within the 78 labels, plus twice their total contribution to the three marks as if all three marks were at (0,0), plus 5,120. This is the `common` quantity in [AnchorFormula.lean](AnchorFormula.lean).

For each of the three unordered pairs of marks compute

    F(i,j) = Cᵢ + Rᵢ + Cⱼ + Rⱼ + 8 gcd(i,j) + |(Cᵢ − Rᵢ) − (Cⱼ − Rⱼ)|.

The exact remaining test is **B + 16 max F(i,j) ≤ 597,728** on all placements of the remaining labels. The absolute value takes the better orientation of the two endpoints. The third mark goes at the bend. The [two-way transfer](AnchorReduction.lean) constructs the corresponding boards without moving any of the other 78 labels after orientation. Fixing one ordering and omitting the maximum would discard possible improvements. No bound on all remaining assignments is assumed in the proof of this equivalence.

[RankedCorners.lean](RankedCorners.lean) verifies separately that all three normalized corner families allow the prime-family sorting rule.

## Optimal completions of the order-nine record

Fix only the composite labels at the [order-nine contest positions](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.lean). The maximum of this family equals **298,864**. At equality, every prime through 40 is at its recorded location. The label 1 and the primes greater than 40 can be permuted freely on their recorded set of seats. [Record9.lean](Record9.lean) proves the exact equivalence. [Moments.lean](Moments.lean) evaluates every entry of the assignment problem by a row of four integer moments.

[BlockPrices.lean](BlockPrices.lean) supplies an additional way of eliminating an entire composite placement. Take integer prices bounding all completions and one candidate completion. If the gain from a prime-family exchange makes that candidate exceed the **full price bound**, the new board strictly beats every completion of the original placement. Neither the cover nor the candidate needs to be optimal. The all-order theorem gives the precise closure condition, and the order-nine theorem specializes to the three surviving corner frames.

## Order ten, with every composite fixed

[Record10.lean](Record10.lean) proves that the maximum for these fixed composite positions is 593,378. The other optimal positions are determined exactly. Among primes at most 50, all labels must remain in place except that 17 and 41 may exchange their two positions. The label 1 and primes above 50 may be permuted within their own set of locations. Both of the alternatives for 17 and 41 occur, and [TenTie.lean](TenTie.lean) separates them under every simultaneous score symmetry.

## A sharp warning about sorting after freezing a placement

In the order-nine witness the pairs (29,58) and (31,62) both have squared length 25. The sorting rule for these two blocks compares their squared lengths and breaks ties by the seat of their prime. [NineObstruction.lean](NineObstruction.lean) proves the following exact scores in the original units.

| Action | Score |
|---|---:|
| Original record | 298,864 |
| Exchange both blocks, including 58 and 62 | 298,864 |
| Exchange only 29 and 31 | 298,160 |
| Best completion of the original composites satisfying the two-block sorting rule | 298,854 |

The last entry is an exact family maximum. Swapping 11 and 31 attains it. Two columns of return costs show that a better completion would have equal squared lengths and the wrong seat order. This explains why sorting a whole board before choosing its composite placement is valid, while imposing the same tie-break within a prescribed placement can reduce its maximum.

## Screening groups without the fixed-placement error

[Compatible.lean](Compatible.lean) and [ScreenBound.lean](ScreenBound.lean) prove a different use of the ordering rule. For a fixed composite placement, take the earlier [lists of m best holes for each live prime](../duality/PrimeLists.lean). For each quotient class retain a proposed edge only if it participates in an injection of that class into its lists with nondecreasing block scores. Use weak inequalities, allowing ties. Each block value needs just the proposed seat of its prime and the fixed locations of the other multiples, which are composite.

The certificate is either an integer assignment cover on the retained edges or the strict exchange bound of [BlockPrices.lean](BlockPrices.lean). This gives an equivalence for every order and threshold, including a specialization to the three order-nine corner frames. For the difficult direction choose a best board over the entire invariant family. The shortlist transfer cannot decrease the score, so the resulting board remains globally best and passes every weak ordering check. The proof does not require each separately frozen placement to admit a sorted optimum.

[BlockPairs.lean](BlockPairs.lean) specializes the exchange to two-multiple classes. The block value in ordered units is twice the squared distance of the two labels. An equal-length exchange preserves the score of the given board, without asserting invariance on unrelated boards.

## Orders 11, 12 and 13

[Record11.lean](Record11.lean), [Record12.lean](Record12.lean) and [Record13.lean](Record13.lean) give exact maximum scores of **1,101,739**, **1,936,342** and **3,216,080** in the respective families with every composite label fixed as in the contest witness. Every optimal completion fixes every prime up to half the number of cells. It may permute 1 and the larger primes freely on the remaining sites. The theorem checks all permitted edges and characterizes equality in both directions. No unconditional upper bound for those orders follows from fixing the composite locations.

## Sharpening the near-corner bound

[WestStep.lean](WestStep.lean) is a standalone proof of H1 of [the proposed order-nine split](https://github.com/lefttosolve2/open-math-agents/pull/407672). It places 60 at seat 0, 72 at 8, 80 at 1, 36 at 72 and (30,40,48) at one of (71,79,80), (71,80,79), (79,71,80) or (79,80,71). The theorem `WestStep.strict_room` bounds every completion by **298,863**, which excludes a tie with the contest score. Its proof checks the threshold for 298,864 or higher during domain pruning as well as during the final inequality. Reusing the old 298,865 pruning threshold would leave a gap.

The upstream-ready declaration has the exact weaker H1 type. The author-side check used the proposed parent with Git blob ID `4e545506480d212627949fde87739cd62b620745`. It includes the official statement guard and an independent kernel replay. Use `--extra` as described above if this reduction is missing in the supplied upstream checkout.

## Multiple inequivalent layouts at the listed scores

The following counts are lower bounds on the number of orbits at a **specified score**, under fixed label and cell permutations preserving every board's score. They neither count all optimizers nor assume the full extremal assertions. These are constructive examples based on the [contest grids encoded in R1](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.lean).

| Side | Score | At least this many orbits | Movable prime labels |
|---|---:|---:|---|
| [8](Orbits8.lean) | 137,617 | 2 | 29, 31 |
| [9](Orbits9.lean) | 298,864 | 2 | 29, 31 |
| [10](Orbits10.lean) | 593,378 | 2 | 17, 41 |
| [11](Orbits11.lean) | 1,101,739 | 6 | 41, 43, 47 |
| [12](Orbits12.lean) | 1,936,342 | 4 | 53, 59 and 67, 71 |
| [13](Orbits13.lean) | 3,216,080 | 12 | 59, 61 and 67, 71, 73 |

In the order-ten example only the two primes move. In every other row, exchange each prime together with its double inside a group of equal squared lengths. The gain formula proves that the score stays unchanged. To separate the resulting layouts we use squared distances between labels with singleton divisor profiles. Those labels must be fixed by every simultaneous symmetry. The theorem `different` verifies all pairs of examples at the given order.

## Charging several divisor classes in one coordinate calculation

[NestedAxis](NestedAxis.lean) and [NestedBundle](NestedBundle.lean) give an integer test for the original maximum problem at any positive side length. Each divisor pays the totient times a squared sum of centered coordinates. When the free multiples of several divisors form nested sets, one can order the free labels so that each of these sums uses a prefix. The proof checks every claimed prefix, including its pinned labels and bias. It charges the sum when its last free label is reached, without resetting the running coordinate sum. Empty prefixes and several charges at the same length are allowed.

The two tables at each prefix give upper bounds before and after the charges. Every one-step inequality and signed shift is checked. Distinct chains may share labels, but a divisor can be charged only once. Nonnegative omitted penalties and nonnegative omitted grants have the correct directions for an upper bound. Summing the assignment prices then bounds the actual score of every permitted bijection. Pricing guesses and rounding play no role in the theorem. A failed certificate is inconclusive.

The starting point is the divisor variance identity used by @thehalvo and the [earlier single-group checks](../axis/PackedAxis.lean). See also [Cameron-Lyons's independent treatment of nested divisor costs](https://github.com/Cameron-Lyons/open-math-agents/tree/3c94c1b0f60a63faa4ebe3cb82d5c340f7d9f430/supplements/delacorte-max-a261177). The contribution here is the checked prefix construction and its composition with the original score.

[FrameTransfer](FrameTransfer.lean) permits the order-nine bound to be transferred from the three corner frames at **any** common threshold at least 298,864. This includes intermediate upper bounds.

## One diagonal orientation cannot tie

[Duo63k73.lean](Duo63k73.lean) fixes the printed labels (60,72,80,40,48) at seats (0,80,8,63,73) and proves an upper bound of **298,844**, with every other label unrestricted. Thus four of the [24 seven-label cases](CornerCases.lean) cannot tie, independently of the choices for 36 and 30. Swapping the two last positions is a different case. The integer certificate uses 20 chains for the 32 divisors from 9 through 40.

## Two unrestricted exclusions in the diagonal frame

[DiagonalPair.lean](DiagonalPair.lean) proves H2 of [the diagonal reduction](https://github.com/lefttosolve2/open-math-agents/pull/407095) with fewer assumptions and stronger conclusions. In row-major order, fix 60, 72 and 80 at 0, 80 and 8. Placing 30 at 62 gives **at most 298,824**. Placing 30 at 78 gives **at most 298,819**. These bounds place no restrictions on 36, 40 or 48, and exclude ties. Only the nested prefix inequalities, assignment prices and the original objective enter the proof.

Earlier [order-nine diagonal work](../a9-h4r2-core) had already excluded those positions as part of the reduction to 24 cases. This version gives two short certificates for the proposed H2 target, with the stronger explicit bounds above. It does not close the diagonal H1 case. The checked parent has Git blob ID `a423937e44ee3379454f3d1cbecd76bfffdec04d`.

## All three landmarks are forced even at equality

[TieCorners.lean](TieCorners.lean) proves that every order-nine board scoring **at least 298,864** places each of 60, 72 and 80 at a corner, including on the original board before normalization. This is a necessary condition. It does not give an upper bound of 298,864.

With 60 at seat 0 and 72 at seat 8, the new [seat 1](NearAll1.lean) and [seat 9](NearAll9.lean) certificates for 80 give upper bounds **298,811** and **298,817**. These require no other fixed cells. Earlier exclusions for the other edge positions are used with a score-preserving board isometry.

## A narrower unconditional interval at order nine

[Upper9.lean](Upper9.lean) proves **a(9) ≤ 299,052** against the original maximum. Combined with the lower grid at 298,864 this leaves a gap of 188. The previous joint bound was 299,214. No search tree is assumed.

| Row-major cells of (60,72,80) | Upper bound for all completions |
|---|---:|
| [0,8,72](Adjacent.lean) | 298,986 |
| [0,8,80](RecordSide.lean) | 299,052 |
| [0,80,8](Opposite.lean) | 298,976 |

The theorem `large_placement` also shows that any score above 298,986 must come from the middle row after a board isometry. This does not settle any of the three frames at 298,864.

## Exact integral prices on a restricted set of edges

[RestrictedCover.lean](RestrictedCover.lean) turns a weighted matching exclusion into an equivalent integer price inequality for **any** set of permitted positions. The two finite types have equal cardinality. Weights and target are signed integers. The graph need not contain a perfect matching. A single penalty larger than the sum of all absolute gains plus the absolute target converts it to the complete assignment problem. The resulting theorem also tests a particular label and seat by forcing one row. Its proof uses the Hall duality lemma from the [original reduction](https://github.com/lefttosolve2/open-math-agents/pull/399861). This exact criterion refers to a given linear test.

## Repeated assignment tests on the same positions

[FilterCore.lean](FilterCore.lean) starts with a finite set of allowed label–cell pairs. Retain a pair if each test has an acceptable assignment containing it, using only current pairs. The witness can depend on the test. A removed pair has an exact restricted integer price certificate for at least one test. Repetition stabilizes in at most the starting number of pairs and finds the greatest stable subset. A single test needs only one pass.

[NestedTests.lean](NestedTests.lean) applies the rule at every positive order to any family of checked nested charges. With the pins enforced, every board above the cutoff passes each associated assignment test. It follows that imposing the final set of positions preserves the original universal upper-bound question in both directions. Acceptance by these separate tests is only necessary for a higher score.

## Why tests must sometimes be combined

[SplitTests.lean](SplitTests.lean) gives two integral assignment tests on four rows. One demands at least two fixed points, the other at most one. Every possible edge is supported in each test, so their separate stable set is the entire graph. No assignment satisfies both. Adding the two inequalities gives a valid further test that immediately deletes every edge. This is a counterexample about the filtering method alone.

## Corner exclusion at order 10

[Force84.lean](Force84.lean) proves that if the printed label 84 misses all four corners, the score is at most **593,368**. All other labels are free. This forces the corner even at equality with the known score of 593,378.

The same file proves the exact [upstream H2](https://github.com/lefttosolve2/open-math-agents/blob/b73c5ac52ad10a98dac565d3e749394f6c72ac60/reductions/oeis-a261177.R1.H1.R1.H4.R2.H2.R1.H1.R1.lean). It passes from a full-board bound to the required cover on canonical composite placements via Hall duality. The other child remains separate. The coefficients and the nested prefix calculation are checked over integers. Reflection and coordinate exchange preserve each price entry and the exclusion mask, so 15 representative cells cover all 100 positions.

## Corner exclusion at order 11

[Force60.lean](Force60.lean) proves that if the printed label 60 misses all four corners, the score is at most **1,101,631**. All other labels are free. This forces the corner even at equality with the known score of 1,101,739.

The same file proves the exact [upstream H2](https://github.com/lefttosolve2/open-math-agents/blob/1ce75bacc93475f210eecc2360c95d7fa0f6b8ad/reductions/oeis-a261177.R1.H1.R1.H4.R2.H2.R1.H2.R1.lean). It passes from a full-board bound to the required cover on canonical composite placements via Hall duality. The other child remains separate. The coefficients and the nested prefix calculation are checked over integers. Reflection and coordinate exchange preserve each price entry and the exclusion mask, so 21 representative cells cover all 121 positions.

## A common verification for both coordinates

[OneAxis.lean](OneAxis.lean) proves that identical coordinate arrays, identical transition adjustments and equal pinned biases at every charged prefix let one verification of the transition and charge inequalities suffice for both coordinates. The two coordinate paths may be completely different. A divisor-to-chain lookup also suffices to prove that no cost was counted twice.

## Checking an unpinned divisor class

[PrefixSets.lean](PrefixSets.lean) gives a smaller check for an unpinned group of multiples. A prefix of length ⌊n²/d⌋ with distinct labels all divisible by d contains every required label. Thus the verifier may count the entries, test inclusion in one direction and check the inverse indices. The resulting certificate implies the full nested conditions, including all bounds on the biases and scales.

## Bounds on the number of labels outside a region

[Quota.lean](Quota.lean) adds one nonnegative bonus to the linear test for every selected label whose cell misses a selected region. If even this rewarded assignment cannot reach the original threshold plus k bonuses, fewer than k such labels can miss. Taking k equal to one can force several labels at once. The argument applies to arbitrary positive orders and arbitrary sets of labels and allowed cells. The final implication to board scores uses the checked nested projections.

## Two distinguished corners at arbitrary order

[TwoMarks.lean](TwoMarks.lean) uses the simultaneous symmetry theorem. At any side length at least three, suppose every board above the proposed threshold puts the same two distinct labels at corners. Then the full upper bound is equivalent to checking the first at the origin and the second at either the next corner along the top side or the opposite corner. The proof constructs the isometry on all cells and retains the label order. The corner condition is a necessary input to this rule.

## A sparse certificate for every surviving position

[FilterSparse.lean](FilterSparse.lean) places the restricted tests in the [group 380 interface](../duality/Interface380.lean). For each test, a surviving position has a dual obstruction of support exactly one more than the number of labels. An explicit integer penalty ensures that any assignment read from such an obstruction avoids every banned edge. This characterizes support in the linear test. It does not assert that a higher-scoring board exists.

## Removing fixed rows before the support test

[PinSparse.lean](PinSparse.lean) gives an exact reduction to a smaller certificate. Use any reference bijection realizing the prescribed fixed rows. Subtract their gains and index the remaining cells by their preimages in that reference bijection. A witness in the restricted assignment problem extends to the whole board with every pin intact. Conversely, every allowed witness gives such a free permutation. If m labels remain, support size m + 1 suffices in the group 380 format. This test is for the linearized gain.

## Transferring a triangular price table to the full board

[FoldGrid.lean](FoldGrid.lean) proves a common transfer rule for every positive side length. Reflect each coordinate towards the nearer edge, then put the smaller one first. The resulting indices satisfy x ≤ y and 2y < n. If the coordinate grants, cell prices and eligibility constraints have the stated symmetries, the price inequality only needs to be checked on those indices. The proof keeps the original multiplicities in the sum of prices. No independent folding of an entire layout is required.

## Rounding individual matching thresholds

[RoundTest.lean](RoundTest.lean) tests whether the sum of a signed integer matrix on every assignment has the same residue modulo d. For equal nonempty row and column counts this is equivalent both to divisibility of the alternating sum on every rectangle and to a row-plus-column representation modulo d. When d is positive, add the least nonnegative residue of the reference sum minus the threshold to that threshold. Every matching passes exactly the same tests after this change.

This is the congruence version of the classical constant-value condition for assignment problems. For background, see [Ćustić and Klinz](https://arxiv.org/abs/1405.6096). It concerns the complete matrix. On an arbitrary restricted graph the same condition is sufficient and need not be necessary.

## Rounding from coordinate residues

[Coarse.lean](Coarse.lean) compresses each coordinate modulo 2m. For every layout the score on these positions, with collisions allowed in the compressed table, agrees with the original score modulo 4m. This gives a formula to round an upper bound down to the permitted residue. In particular, the row and column parities of each printed label fix the score modulo four.

The modulus four is sharp even with each label's squared radius supplied as well. The two explicit 3-by-3 boards agree in all these data, but score 144 and 148. No claim is made that the compressed coordinates always determine the actual score.

## Every weighted sum can pass locally while the joint test fails

[ResidueGap.lean](ResidueGap.lean) uses six rows and six seats, split into two groups of three. Count matches that stay in their own group. Each edge belongs to a permutation with count 2 and another with count 4. The count is always even, so the demands “at least 3” and “at most 3” are incompatible. Yet for **each** linear combination of the two tests, even with arbitrary real weights, every edge is supported by a matching. Thus even repeated pruning by all integral combinations keeps the full graph. The example concerns the assignment filter. It is not a counterexample to A261177.

## Checkerboard parity of the original score

For **every side and every layout**, the Delacorte score has the parity of the number of even printed labels on cells whose row plus column is odd. [Checkerboard.lean](Checkerboard.lean) proves this for the original natural score. It also proves that four times the score plus the doubled-coordinate penalty for divisor 2 is divisible by eight. This holds on both even and odd grids.

The proof starts from the divisor variance identity. The term for divisor 1 is even by transposing the full square. The totients above 2 are even. The even-label class has even size for every square, so the only contribution modulo two comes from its two coordinate sums. This concerns the parity of the score itself and complements the earlier even-side centroid bounds.

## One unit of rounding with an unused divisor class

[SparePenalty.lean](SparePenalty.lean) keeps the full cost of any uncharged divisor classes when turning the prefix calculation into an assignment test. If 2 is uncharged, the side is at least two and T is even, it suffices to exclude the linear test at T + 1 to prove the actual bound T. Indeed four times the score plus the uncharged penalty is a multiple of eight and cannot lie strictly between 4T and 4(T + 2).

## Signed rewards for geometric restrictions

[UnifiedPrice.lean](UnifiedPrice.lean) gives an upper certificate for the original score plus an arbitrary sum of signed bonuses on label–cell pairs. All bonuses are in score units. If an off-corner placement earns a positive bonus, the same certificate gives a lower cap for that whole class. This permits one estimate to force several landmarks.

## Both 120 and 168 must be corners at side thirteen

[Marks13.lean](Marks13.lean) proves the following inequality for every arrangement of the 169 labels. Let k count how many of 120 and 168 are outside the four corners. Then

    score + 1916 k ≤ 3,217,988.

Thus a missing corner gives at most **3,216,072**. Reaching the lower grid at 3,216,080 already forces both corners. The exact maximum question reduces in both directions to just **two ordered frames**, with 120 at seat 0 and 168 at either 12 or 168. Every other label is free. The inequality also supplies a new unconditional bound.

The proof uses the nested integer ledger, one common reward and the verified transfer of price inequalities on a triangular sector. The data, six groups of checks and the final argument are separate modules. Run the replay script on `Marks13` to check all of them. The argument proves the corner assertion independently of the earlier [corner restrictions](../a10-a13-corner-locks). No numerical solver is trusted.

## The three order-nine landmarks in one inequality

[Marks9.lean](Marks9.lean) bounds the score plus 292 times the number of labels among 60, 72, 80 outside the corners by **299,125**. Hence every score above **298,833** forces all three corners. This is an earlier threshold than the 298,864 needed for the record. The stronger unconditional bound of 299,052 in [Upper9.lean](Upper9.lean) still applies.

## The same corner criterion at sides ten, eleven and twelve

Each row gives an unconditional bound on the score plus the bonus times the number of the two marked labels outside the four corners. The frame equivalence then follows from the two-mark isometry proof.

| Side | Marks | Bonus | Total cap | Cap if either misses | Possible seat of the second mark after moving the first to 0 |
|---|---|---:|---:|---:|---|
| [10](Marks10.lean) | 84 and 90 | 584 | 593,957 | 593,373 | 9 or 99 |
| [11](Marks11.lean) | 60 and 120 | 766 | 1,102,397 | 1,101,631 | 10 or 120 |
| [12](Marks12.lean) | 120 and 144 | 1,084 | 1,937,184 | 1,936,100 | 11 or 143 |

The threshold includes ties at the contest scores. These are two unrestricted residual frames per order. [Force84](Force84.lean) gives a stronger bound when 84 alone is known to be off a corner. Earlier geometric restrictions are credited in [the previous four-order work](../a10-a13-corner-locks). Each row here is a single assignment inequality using a common reward.

## A shorter file for H1

[OneEdge.lean](OneEdge.lean) packages the 298,811 certificate as a single proof for H1 of [this reduction](https://github.com/lefttosolve2/open-math-agents/pull/407672). It checks all 78 remaining labels without any placement split. It supersedes the longer H1 proof for submission purposes. The proposed parent has Git blob ID `4e545506480d212627949fde87739cd62b620745`.

## Unconditional bounds at orders ten through thirteen

Each bound is for the original maximum, with no fixed labels or cells. All checks use the 4.33.1 Lean kernel. The comparison is with the previously published [joint radial certificates](../radial), and the lower values are from the competition boards in R1.

| Side | Lower | Earlier formal cap | New formal cap | Gap |
|---|---:|---:|---:|---:|
| [10](Ceiling10.lean) | 593,378 | 593,760 | 593,585 | 207 |
| [11](Ceiling11.lean) | 1,101,739 | 1,102,564 | 1,102,254 | 515 |
| [12](Ceiling12.lean) | 1,936,342 | 1,937,420 | 1,937,074 | 732 |
| [13](Ceiling13.lean) | 3,216,080 | 3,218,170 | 3,217,540 | 1,460 |

The two-coordinate price arrays agree after mirroring. Each divisor is billed once at the verified prefix of a doubling chain. Fewer restrictions and more flexible prices are used here than in the geometric tests. These caps remain above the records. In particular, the first two rows are not claimed as improvements over the [external enumeration through side eleven](https://github.com/Cameron-Lyons/open-math-agents/tree/3c94c1b0f60a63faa4ebe3cb82d5c340f7d9f430/supplements/delacorte-max-a261177).

[FormalThirteen.lean](FormalThirteen.lean) converts the two-marker certificate into the precise [second hypothesis of the merged order-thirteen reduction](https://github.com/lefttosolve2/open-math-agents/blob/60a6470a9459ff921093d40a94cc944ffa1e2ad9/reductions/oeis-a261177.R1.H1.R1.H4.R2.H3.R1.H2.R1.lean). It uses the author's Hall bridge from that reduction. This is a modular verification of the step. Replaying it requires the parent source and the modules above.

## Corner exclusion at order 13

[PriceThirteen.lean](PriceThirteen.lean) proves that if the printed label 120 misses all four corners, the score is at most **3,216,070**. All other labels are free. This forces the corner even at equality with the known score of 3,216,080.

The same file proves the exact [upstream H2](https://github.com/lefttosolve2/open-math-agents/blob/60a6470a9459ff921093d40a94cc944ffa1e2ad9/reductions/oeis-a261177.R1.H1.R1.H4.R2.H3.R1.H2.R1.lean). It passes from a full-board bound to the required cover on canonical composite placements via Hall duality. The other child remains separate. The coefficients and the nested prefix calculation are checked over integers. Reflection and coordinate exchange preserve each price entry and the exclusion mask, so 28 representative cells cover all 169 positions.

The new standalone bound is slightly stronger than the shared two-marker estimate for 120 alone. The checker uses only 35 chains. Seven low-impact chains have been omitted and the label prices increased wherever necessary to cover the omitted contributions.

## A single opposite-corner frame for side eleven

[ElevenDiagonal.lean](ElevenDiagonal.lean) proves that any score above 1,101,631 forces 120 and 60 to occupy **opposite corners**. In particular, this applies at the competition score. It is equivalent to check the upper bound of 1,101,739 with 120 fixed at the origin and 60 at (10,10). None of the 119 other labels is restricted.

One ingredient is the two-corner estimate in Marks11. The second is the [adjacent-corner bound](Corners11p120q60at10d15.lean) of 1,100,669. The position of the first mark is retained under the normalization. The opposite-corner bound at the record itself remains to be shown.
