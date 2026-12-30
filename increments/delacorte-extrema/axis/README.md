# Per-board upper certificates for the Delacorte numbers

Liuning Peng (@Magicalliuning), AI-assisted research and Lean formalization. [Problem](https://oeis.org/A261177) · [previous bounds](../radial)

**Order eight.** For the 24-at-57 family, see [the upstream statement check](CompareEight.lean), [exact maximum](SharpStep.lean) and [focused replay](replay-eight.sh). This result covers one inherited family.

[DualAxis](DualAxis.lean) checks integer potentials along partial coordinate sums. [Price](Price.lean) combines them with a single assignment cover for all free cells. For a divisor d, remove its pinned multiples and record their exact coordinate sums. For each remaining multiple use a fee for its row and another for its column. A potential indexed by step and cumulative coordinate must dominate every incoming transition plus the new fee. The potential in each possible final state is bounded by the true quadratic penalty in that coordinate plus a margin. Credits from one divisor are charged at most once.

The theorem `Dual.account` bounds the original natural score of the inverse filling under exactly the pins and allowed placements checked by the price inequalities. The application must supply the data and prove its hypotheses. This is a certificate verifier, with no assumption that the prices or the underlying LP are optimal. All new declarations are checked on Lean 4.33.1 with the standard axioms.

The method builds on @thehalvo's divisor identity and @damred's [eight-square coordinate and assignment bounds](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/proofs/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.lean). The formulation here uses supplied nonnegative prefix potentials on variable-length grids with integer margins. The underlying moment method has earlier contest precedents, including Pavlovsky. No priority claim.

To replay, run `lake env bash /path/to/axis/replay.sh /path/to/open-math-agents` with prepared Mathlib and the upstream statement from 5f73127882de7fa99ba0ef8b43f070bfea2f1195. The script uses neighboring folders in this repository.

## Excluded side-nine frames

Coordinates start at zero. Printed label 60 is fixed at (0,0). All remaining labels outside these three are unrestricted. A ceiling strictly below 298,864 excludes even a tie. See [the exact fifteen-frame reduction](../radial/Frame9.lean). Each certificate contains all the integers that Lean checks.

| Position of 72 | Position of 80 | Ceiling |
|---|---|---:|
|(8,8)|(0,1)|[298,766](Frame9_80_1.lean)|
|(0,8)|(8,7)|[298,862](Frame9_8_79.lean)|
|(8,8)|(0,7)|[298,795](Frame9_80_7.lean)|
|(8,8)|(1,8)|[298,810](Frame9_80_17.lean)|
|(8,8)|(7,8)|[298,768](Frame9_80_71.lean)|
|(0,8)|(7,0)|[298,856](Frame9_8_63.lean)|
|(0,8)|(7,8)|[298,847](Frame9_8_71.lean)|
|(0,8)|(8,1)|[298,849](Frame9_8_73.lean)|

## Exact seven-frame reduction

[DelacorteRadialBound.Nine.seven](Seven.lean) is an equivalence for the actual upper bound a(9) ≤ 298,864. It applies the [previous symmetry theorem](../../qa/Grid.lean) via [Frame9](../radial/Frame9.lean) and removes eight of fifteen normalized placements using the integer certificates above.

With 60 at (0,0), the remaining possibilities for (72,80) are as follows.

* 72 at (0,8), with 80 in {(0,1), (0,7), (1,0), (1,8), (8,0), (8,8)}.
* 72 at (8,8), with 80 at (0,8).

Each frame still requires an upper bound over all placements of the other 78 labels. The statement covers every possible counterexample, without requiring a priori membership in the symmetry orbit of a contest layout. A separate theorem `filter_frame` applies at equality too.

## Side eight, the remaining 24-at-57 step

[SixSeats.lean](SixSeats.lean) treats the [H4 branch of the eight-square packing problem](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean). Print labels 1 to 64. Number seats 0 to 63 by rows. The step fixes 60 at 0, 30 at 63, 48 at 7, 36 at 56, 24 at 57 and 12 at 23 or 47.

To exceed 137,617, label 42 must occupy **one of 1, 6, 8, 48, 55, 62**. Outside these six seats, the upper bound is [137,611 when 12 is at 23](Limit23.lean) and [137,614 when 12 is at 47](Limit47.lean). The proof checks the actual fourfold centered score of the parent step. [Pavlovsky](https://dxdy.ru/post1052195.html#p1052195) reported the full numerical answer in 2015. This result verifies only a conditional part of the upper bound in Lean.
The companion [four-step reduction](Reduction8.lean) uses the exact upstream import above. Compile it separately with the corresponding OMAReductions module available. The main certificate replay does not import it. The first step is the six-seat confinement. Subsequent steps ask for upper bounds at the remaining seats.

## Branching on label 48

Keep 60 at (0,0) and 72 at (0,8). If 80 is at (0,7), the upper bound is [298,845 with 48 at (8,8)](Sub9t7k80.lean), or [298,862 for all other locations of 48](Sub9t7k0.lean). Thus neither case can tie the record. PackedAxis and PackedPrice store each row of the integer potential in a natural number. The Lean checks use the decoded entries for every transition and final state.

If 80 is at (1,8), then depending on the position of printed label 48 the bounds are [298,814 at (8,8)](Sub9t17k80.lean), [298,812 at (8,7)](Sub9t17k79.lean) and [298,850 elsewhere](Sub9t17k0.lean).

[Theorem Nine.five](Five.lean) joins both splits with the earlier seven-frame equivalence. Only five placements remain. With 60 at (0,0) and 72 at (0,8), the remaining positions of 80 are (0,1), (1,0), (8,0) and (8,8). With 72 at (8,8), only (0,8) remains for 80. There is no restriction on the placements of the other 78 labels. The bounds do not settle the whole maximum.

## Side eight, the branch with 42 at 62 and 12 at 47

[Right47.lean](Right47.lean) proves the parent fourfold upper bound 550,468, or 137,617 in the original units, whenever printed labels (60,30,48,36,24,12,42) occupy row-major seats (0,63,7,56,57,47,62). If 54 is off seat 1 we get at most 137,607. When 54 is at 1, the three cases for 32 are seats 58, 61 and all others. Each has an exact upper certificate at 137,617. These are bounds, not assertions of attainment.

The [complete right-edge restriction](Right23.lean) for 42 at 62 leaves only 12 at 23, 54 at 1, 18 at 47, 63 at 6, and 20 at either 58 or 61 in a hypothetical strict improvement. [The child reduction](RightStep.lean) expresses the two remaining cases in the original fourfold units. Compile it with the pending parent [Reduction8](Reduction8.lean) under its OMAReductions module name. The restriction is necessary. Neither surviving case is settled by these certificates.

## Branching directly on seats of the eight-square frame

The following branches all use the fixed printed labels 60,30,48,36,24 at seats 0,63,7,56,57 respectively, in row-major order starting at zero. Each branch also fixes the named seats of 12 and 42. There is no assumption on the choices of other labels. The proof splits on actual equality of seats and certifies a strict ceiling of 137,618 in the original units by integer prefix potentials. This addresses the conditional maximum, with prior numerical precedent as above. Checks are local and do not report any external merge.

| Label 12 | Label 42 | Price tables | Checked bound |
|---:|---:|---:|---:|
|23|8|10|[137,617](Frame23LeftTop.lean)|
|47|8|15|[137,617](Frame47LeftTop.lean)|
|47|48|15|[137,617](Frame47LeftBottom.lean)|
|23|48|18|[137,617](Frame23LeftBottom.lean)|

[LeftTop.lean](LeftTop.lean) joins the two rows for 42 at seat 8. Every completion in this subcase, for either of the allowed seats of 12, scores at most 137,617.

[LeftBottom.lean](LeftBottom.lean) closes seat 48. The theorem [Eight.left](LeftDone.lean) therefore verifies the whole left-edge step for both seats of 42 and either seat of 12. There are 58 leaf certificates across the four cases. The score threshold applies to all completions of this frame.

## Exact divisor profiles on all orders

[Profiles.lean](Profiles.lean) replaces the two-label gcd test by a test on each individual label. For N printed labels the profile is the set of positive divisors at most ⌊N/2⌋. A permutation preserves every off-diagonal gcd if and only if it keeps each label in its profile class. Indeed, every divisor d in this range has at least two multiples, so a common divisor with another label detects membership. Conversely every off-diagonal gcd lies in this range.

For every square of side at least three, [the simultaneous symmetry theorem](../../qa/Grid.lean) thus permits exactly arbitrary permutations within these classes together with distance-preserving cell maps. This includes the large-prime and 1 class. For earlier related results see [JinkaiLiu's 49-label classification](https://github.com/JinkaiLiu/delacorte-seven/blob/69f1e7cbd4bbdd5922c586fd0e4bb29e8cc0dc95/research/LabelSymmetry.lean), the [earlier board theorem](https://github.com/Magicalliuning/math-research-supplements/tree/8b02b5647b2a51313c7397333c8f1f2d97b34891/delacorte) and the identical-profile sorting in the [separate H4.R1](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H4.R1.lean).

## The whole eight-square 24-at-57 step reduces to two frames

[Confinement.lean](Confinement.lean) combines [the six-seat bound](SixSeats.lean), [the three outer seats](SideGroup.lean), [the two left seats](LeftDone.lean) and [the remaining right seat](Right23.lean). The score is in the upstream fourfold units. If a placement in the inherited frame has objective greater than 550,468, its printed labels must satisfy all of the following.

| Label | 60 | 30 | 48 | 36 | 24 | 42 | 12 | 54 | 18 | 63 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Seat | 0 | 63 | 7 | 56 | 57 | 62 | 23 | 1 | 47 | 6 | 58 or 61 |

By `exact_residual`, the upper bound over the original branch is equivalent to the upper bound on these two frames. This leaves other branches of the order-eight problem untouched. The parameter choices and the score follow the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean).

[Forced.lean](Forced.lean) adds five further mandatory positions for a strict improvement in either of these frames. Printed **45, 40, 28, 56, 16** must occupy **48, 15, 55, 8, 49**, respectively. The last restriction uses separate checks at 20 in 58 and 20 in 61. The theorem `exact_tight` is an equivalence of upper bounds. No restrictions are imposed on which completions are permutations beyond the inherited domain and these placements.

[OrderedEight.lean](OrderedEight.lean) proves that the upstream objective equals four times the unordered integer score. The two relabelings 7 ↔ 49 and 32 ↔ 64 preserve both the score and every pin of the tight frame. Thus we can take 7 before 49 and 32 before 64 by seat index.

[TwoPairs.lean](TwoPairs.lean) then locates **both** 32 and 64 by testing only the position of 32, applying this bound after the swap as well, and using injectivity. In these ordered representatives the triple of seats for printed (20,32,64) is exactly one of **(58,2,61)** or **(61,5,58)** for any strict improvement. The upper bound in the original 24-at-57 frame is equivalent to the bound for these two ordered families. In particular this is a restriction on representatives. Swapping the named labels back retains the original score. See also [the earlier upstream permutation lemma](https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/reductions/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.lean#L2526-L2561).

[LeftStep.lean](LeftStep.lean) packages the four checked left-edge cases as separate upstream hypotheses to keep the integer tables within the per-file proof limits. This file compiles separately under the exact OMAReductions import of [Reduction8.lean](Reduction8.lean). The original statement guard was checked with that parent staged locally. The four modular proofs appear above. Submission depends on the upstream parent landing.

[Chain61.lean](Chain61.lean) treats the second ordered family, with (20,32,64) at (61,5,58). A strict improvement there also requires **27, 15, 9, 25, 50, 14, 8** at seats **54, 14, 13, 22, 40, 9, 53** respectively. Together with the earlier constraints, this fixes 25 of the 64 positions. The remaining universal check in this family is the upper bound on `frame61`. Each exclusion refers only to pins already proved or to its explicit subcase.

[Finish61.lean](Finish61.lean) bounds **every** completion of `frame61` by 137,617. The four final certificates distinguish whether label 35 occupies seat 59 and whether label 6 occupies seat 17. The four bounds range from 137,616 to 137,617. The other ordered family, where 20 is at 58, is outside the scope of this file.

[Eliminate61.lean](Eliminate61.lean) returns this result to the initial 24-at-57 problem. Even without ordering 32 and 64 in advance, **every** completion with 20 at 61 has objective at most 550,468. In particular every hypothetical strict improvement has 20 at 58. The recorded order-eight maximum is still possible in the latter branch.

[Chain58.lean](Chain58.lean) treats the other family, with (20,32,64) at (58,2,61). Printed **27, 15, 25, 50, 10** must also occupy **54, 14, 22, 40, 4** in any hypothetical strict improvement in this family. The definitions of both frames specify only seat equalities. There are no extra ordering or price constraints on their free positions.

[Chains.lean](Chains.lean) verifies both directions of the reduction of the original 24-at-57 upper bound to the conjunction of the upper bounds over the 23-pin and 25-pin frames. By [Finish61.lean](Finish61.lean), only the first of these two upper bounds remains to be checked.

## Closing the 24-at-57 upper bound

[CompleteStep.lean](CompleteStep.lean) bounds every completion in this order-eight subproblem by **137,617**. The hypotheses fix printed 60, 30, 48, 36, 24 to zero-based row-major seats 0, 63, 7, 56, 57. Label 12 occupies seat 23 or 47. There are no further assumptions. [CompareEight.lean](CompareEight.lean) has exactly the H4 type of [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean#L39).

To check the last case, [Frame58Upper.lean](Frame58Upper.lean) partitions all remaining possibilities by equality tests on actual seats. Its 29 leaves use separate exact integer tables. [Finish58.lean](Finish58.lean) connects the split to the frame containing the record, and [Chains.lean](Chains.lean) transfers the two final frame bounds back to the whole inherited branch. No assumption on the soundness of the numerical search is used. This proof alone does not settle other order-eight families, other orders, or the full OEIS assertion.

The frame and objective follow the upstream chain, including work by @damred and @thehalvo. See also [Pavlovsky's 2015 report](https://dxdy.ru/post1052195.html#p1052195). This is a Lean verification of a conditional upper bound. It makes no priority claim for the competition value.

## Sharpness and reproduction

[SharpStep.lean](SharpStep.lean) proves that the maximum of the inherited family is **exactly 137,617** in the original natural-valued score. [RecordEight.lean](RecordEight.lean) reflects the [contest witness as recorded in the upstream lower bound](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.lean#L148) across the other diagonal and interchanges 32 and 64. Lean checks the two inverse tables, all 23 final pins, the unordered score, the upstream natural score and the fourfold integer objective. The contest witness is prior work, with the upstream lower-bound verification credited to @Abomination81 and @thehalvo.

For just the order-eight result and the direct check against the H4 declaration, run `lake env bash /path/to/axis/replay-eight.sh /path/to/open-math-agents` in the prepared Lean 4.33.1 environment. Use upstream revision `5f73127882de7fa99ba0ef8b43f070bfea2f1195`. The script compiles the listed modules in dependency order into a temporary directory. Append `--kernel` for an additional kernel replay of each local module. The inherited upstream statement file contains the open problem. Its unproved declaration is not used in the proofs. See the axiom reports in [verification.txt](verification.txt).

## Additional restrictions in the two near-west frames at order nine

Normalize 60 at (0,0) and 72 at (0,8). Suppose 80 is at (0,1) or (1,0). A board scoring at least 298,864 must put 36 at (8,0). If it does not, the respective bounds are [298,851](West1x36.lean) and [298,837](West9x36.lean). Each bound uses all completions, including ties with no prescribed radius for another label.

[West.lean](West.lean) forces additional placements for both of these near-corner frames. Number the cells by rows from zero. Label 36 occupies 72 and 24 occupies either 18 or 54. The triple of positions of (30,40,48) must be (71,79,80), (71,80,79) or (79,71,80). The estimates apply at equality as well as above the record. The tightest of these exclusion certificates bounds the score by 298,863, one below the record.

The theorem `Nine.smaller` is an equivalence for the original upper bound at 298,864. It leaves twelve near-corner frames of eight fixed labels and three all-corner placements of the original three landmarks. The remaining labels are unrestricted. No universal bound on these surviving families is asserted.
