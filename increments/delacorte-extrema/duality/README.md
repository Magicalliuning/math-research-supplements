# Exact assignment duality and minimum support of an infeasibility certificate

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance. [Source and licensing](NOTICE.md) · [Lean proof](Sparse.lean) · [Earlier reduction](../composite)

Let P and R be finite types in bijection, each with k elements. Given signed integer profits W, seek signed prices u and v with u(i)+v(j) ≥ W(i,j) and total at most t, where t may be rational. Set x = (−u,−v). The price inequalities have coefficient rows eᵢ + eⱼ on the two respective blocks and right-hand sides −W(i,j). One more row of all minus ones sets the budget.

* **equal_value** supplies primal and dual optima for the system without the budget. The assignment multiplier is supported on the edges of one perfect matching. The dual objective, negated price sum and negated profit agree. The theorem quantifies over every rational feasible competitor.
* **threshold_iff** proves existence of integral prices at the given budget if and only if the augmented system has no rational infeasibility certificate with exactly k+1 nonzeros. A violating matching supplies unit weights on its k edges and one on the budget row. An identity submatrix proves that this meets the rank-plus-one test.
* **sharp** proves minimality of that support size for this formulation. Every certificate must use the budget row and at least one edge incident to every first-block index.

The certificate test follows [OpenAI group 380](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/380.md). The proof here is elementary, using the optimal matching and integral cover already constructed in our Delacorte reduction from Hall's theorem. It does not assert a new LP algorithm or a complexity bound for the quadratic assignment problem. General LP certificates do not by themselves establish integrality of an arbitrary relaxation.

## Replay

Use a prepared Mathlib environment with Lean 4.33.1. Run `lake env bash /path/to/duality/replay.sh /path/to/open-math-agents` with the original A261177 statement, R1 and R1.H1.R1 at upstream commit 5f73127882de7fa99ba0ef8b43f070bfea2f1195. The script takes the assignment lemma from the adjacent composite folder. The verification log lists the scope of the check. The proof does not use the unproved declaration in the platform's root file.

## Return to every original board

[Original.lean](Original.lean) proves `sparse_grid` for every side n and natural cutoff T. A board exceeds T exactly when some canonical placement of all composite labels has a certificate of infeasible prices with k+1 nonzero entries. For such an injection x, the unoccupied cells are the columns of the assignment table. A placement attaining the counterexample is recovered by `recover`, and the converse takes the unit weights of its matching together with the budget row.

Here k counts the primes through n² and the label 1. For sides 8, 9, 10, 11, 12, 13 the minimum support sizes are 20, 24, 27, 32, 36, 41 respectively, whenever a certificate exists. The proof retains all composite positions. The omitted labels may move between different radii. This is a support statement for each fixed composite placement. It does not bound the number of such placements or decide if any passing certificate exists.

## A single test for covered families of placements

[OrbitCertificate.lean](OrbitCertificate.lean) proves that for **any** predicate on composite injections the conditional score bound is equivalent to absence of these sparse obstructions. The lemma `extend` reconstructs an actual complete board from the matching. For the unrestricted problem it suffices that each strict improver has a representative in the family with equal or greater score (`uniform`).

[The side-nine specialization](../axis/Five.lean) uses the earlier score symmetry theorem and all price exclusions for label 48. The theorem `five_sparse` is the following exact statement. The maximum is at most 298,864 if and only if no placement of the 58 composites satisfying one of the five surviving frames admits a rational certificate with exactly 24 nonzero entries. There are no hidden constraints on the other labels. Ruling out the certificates across all such injections is still required.

The full replay now includes the neighboring qa, radial and axis dependencies. Append `--assignment-only` to check just the general LP and grid equivalence.

## Why the locations and all completion edges are needed

[TestRadii.lean](TestRadii.lean) uses the [3 by 3 OEIS example](https://oeis.org/A261177). The initial board has score 180. Exchange printed labels 4 and 6. Each label keeps its radius but the score is 164. The best completion of this new composite placement has score **172** (exchange 3 and 7). Exact integral price inequalities prove the two different optimum values 180 and 172. Even the best completion value cannot in general be inferred from just the composite radii.

In a separate test, swap 1 and 2 in the original grid and keep the composites in place. This produces score 170. All completions with those same per-label radii score at most 170. Free reassignment attains 180. This rules out freezing the radii of the remaining labels as a general normalization. It does not concern the optimality of a particular competition record at a larger size.

## Every minimal certificate is a matching

[Decode.lean](Decode.lean) proves both margins of any certificate equal its positive budget multiplier. With k+1 nonzero entries, the remaining k entries must meet every row and every column. Consequently the matrix of these entries is a positive scalar multiple of a permutation matrix, and the scalar equals the budget coefficient. The theorem `read_board` pins the matching directly to the given nonzero pattern and proves its strict score improvement. The earlier `extend` lemma then fills the free sites. No further search for a matching is required at this support size.

## Direct numbered matrix interface

[Interface380.lean](Interface380.lean) numbers both finite index sets, preserving feasibility, transpose annihilation, the dot product, support and rank. Its theorem `original_format` uses the two exact declarations from [OpenAI's specification](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Optimization/LinearProgramming/Specification.lean) as described in [NOTICE.md](NOTICE.md). The rest of the proof runs locally on the rational assignment system. It does not invoke a general LP solver.

[CertifiedGrid.lean](CertifiedGrid.lean) proves the direct equivalence for any fixed injection of composites and any natural threshold. At side nine, each of the five frame families leaves a choice of placements of 58 composite labels, three of them fixed. For **each** such placement there are exactly 530 rows and 46 columns. An improvement is equivalent to a certificate with exactly 24 nonzero entries for at least one of these matrices. The support of such a certificate identifies the 23 matching edges. The theorem `numbered_nine` is an equivalence with the original upper bound, which remains open.

## Only the best m holes per active prime are needed

[Top.lean](Top.lean) treats any rectangular assignment with m rows. Keep m distinct columns with the largest profits in each row, breaking ties arbitrarily. Every injection can be replaced by an injection using only these lists, preserving every original choice already on its list and weakly increasing every row's profit. For Hall's condition, freeze the retained choices to singletons. A set of rows containing a changed row has at least m neighbors. All other sets already have a matching.

This is an elementary use of Hall's theorem. For a related heavy-edge exchange in general weighted graph matching see [ISAAC 2021, paper 48](https://doi.org/10.4230/LIPIcs.ISAAC.2021.48). The settings and the list sizes differ. No priority claim is made for the matching technique.

[ShortPrice.lean](ShortPrice.lean) starts with a square integer problem containing zero rows. If m rows remain after discarding zero rows, the exact upper-bound test is a signed price for every remaining row and a nonnegative price for every column. Enforce the sum-of-prices inequality only on the m² retained edges. The converse uses a constant shift of optimal integral prices so that the minimum column price is zero. The discarded rows then have nonnegative prices. Empty types are allowed.

[PrimeLists.lean](PrimeLists.lean) applies this equivalence to the original extremum for every n and T, and to all five remaining frames for order nine. Fix all composites. The label 1 and primes greater than n²/2 have zero profit after removing the gcd-one baseline. For each remaining prime take **its own list** of the best m holes, ranked by the full integer profit for this composite placement. The original unrestricted maximum is bounded exactly when all the indicated placements admit these reduced price covers. This still requires controlling the composite placements. In particular, a shortlist cannot be reused for an unrelated placement.

| Side | Holes | Active primes | Full edge inequalities | Retained edge inequalities |
|---:|---:|---:|---:|---:|
| 8 | 19 | 11 | 361 | 121 |
| 9 | 23 | 12 | 529 | 144 |
| 10 | 26 | 15 | 676 | 225 |
| 11 | 31 | 17 | 961 | 289 |
| 12 | 35 | 20 | 1,225 | 400 |
| 13 | 40 | 23 | 1,600 | 529 |

The counts refer to matching edges only. The shortened price system also has one nonnegativity constraint per hole and one total budget constraint. Checking that the lists are valid uses comparisons with omitted profits. The gcd bound uses [Counting.lean](../../qa/Counting.lean). Earlier coprime-label assignment searches are credited in the [composite reduction](../composite). The neutral-label geometry in [the separate upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H4.R1.lean) is complementary.

## Sorting equal divisor profiles without freezing prime locations

[FrameShort.lean](FrameShort.lean) combines the [all-orders characterization](../axis/Profiles.lean) with the five-frame and shortened-price theorems. Within any nonempty family closed under swaps of equal divisor profiles, each layout has an equally scoring representative in the family with all profile classes sorted by row-major seat.

For order nine, the three landmarks 60, 72 and 80 have singleton profiles. Thus `ordered_nine` allows three additional tests on the composite injection. Label 27 precedes 81, label 32 precedes 64, and at least one hole precedes 49. The last condition follows by exchanging 7 with 49. It does **not** freeze the position of 7 in an optimal completion. All holes enter the ranking for each prime. Both implications in the equivalence retain the original cutoff 298,864.

The upper bound is still open. We have reduced the domain of injections and the number of matching edges to cover for each one. Related prior work includes [the upstream swap lemma](https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/reductions/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.lean#L2526-L2561) and the earlier sorting cited with Profiles. Here we apply the criterion to the composite and prime split, including swaps across that split.
