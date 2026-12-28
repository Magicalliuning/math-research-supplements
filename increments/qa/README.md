# Simultaneous score symmetries for symmetric quadratic assignment

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance in mathematical research and Lean formalization. Author-side verification, 29 December 2026 (UTC+8).

[Theorem statements](Public.lean) · [type and axiom checks](Audit.lean) · [build output](verification.txt)

For a bijection p from labels to sites, Q(p) is the sum over i < j of A(i,j) B(p(i),p(j)). Both tables are real, symmetric and zero on the diagonal. The property tested is Q(h ∘ p ∘ g⁻¹) = Q(p) for **every** p, with g and h fixed. The equivalence e witnesses equal finite cardinalities. The arbitrary linear order on the labels only chooses each unordered pair once.

1. **Paired.theorem1** (N ≥ 4). The centered row effects and the zero-row-sum residuals each have to transform by a common sign on the two sides. Each test is vacuous if either component in it vanishes. The signs are independent. See [Split](Split.lean), [Outer](Outer.lean) and [Score](Score.lean).
2. **Paired.theorem2** (N ≥ 4). Suppose A is nonnegative, has a positive edge and has at least two zero rows. Their class is strictly larger than every other class under constant difference on external columns. For every nonadditive B, simultaneous preservation is equivalent to separate preservation. [Anchors](Anchors.lean) spells out the class-size hypothesis as a cardinality inequality.
3. **Paired.theorem3** (N = 5 or N ≥ 7). Set A(i,j) = f(gcd(i,j)) off the diagonal on labels 1 through N. Assume f is injective on 1 through floor(N/2), with f(1) a strict maximum or strict minimum on that interval. For every nonadditive B the exact criterion is preservation of each off-diagonal gcd by g and of B by h. Nonadditivity means there is no z with B(i,j) = z(i) + z(j) for all distinct i,j.

## Arithmetic proof

[Counting](Counting.lean) and [GcdCore](GcdCore.lean) use only one prime above N/2, from Mathlib's Bertrand theorem. Normalize the weights so f(1) = 0 and the other values are positive. Take the zero rows 1 and that prime. If they move to nonzero twins of gcd d, the inverse images of the original zero rows are also nonzero twins. For the latter pair let m be the larger label divided by their gcd. Then m ≥ 2 and every nontrivial divisor of the larger label is divisible by m. Each label k either is a multiple of m or has image divisible by d, by the rectangle identity. Thus N ≤ floor(N/m) + floor(N/d). This forces N even and d = 2. The only possible target pair is 2 and 4, distinguished by column 8. This includes N = 10 without a separate enumeration.

## Scope and sources

These results concern the score function, leaving the maxima of [OEIS A261177](https://oeis.org/A261177) outside their scope. Our [earlier all-orders square-grid theorem](../../delacorte) used a different geometric argument. [Swap](Swap.lean) adapts its exchange identities. The seven-by-seven label calculation by [JinkaiLiu](https://github.com/JinkaiLiu/delacorte-seven/blob/main/research/LabelSymmetry.lean) concerns 49 labels. Background includes [Kondor, Proposition 3.2](https://people.cs.uchicago.edu/~risi/papers/KondorSODA10.pdf) and the Bookhold criterion in [Punnen and Kabadi, Theorems 13–14](https://optimization-online.org/wp-content/uploads/2011/11/3255.pdf). No priority claim is made. The three equivalences are extended below.

## Replay

Use Lean 4.33.1 with a prepared matching Mathlib environment (source archive commit 0df444a360eaa60ab8c11dca51a86af692955474). From that workspace run `lake env bash /absolute/path/to/increments/qa/replay.sh`. The module order is in [modules.txt](modules.txt). The recorded clean build used the installed compiler with an explicit dependency search path, a fresh output directory and warnings as errors. The reported transitive axioms are propext, Classical.choice and Quot.sound. No independent review is implied.

## Euclidean sites and the original square grid

[Rank](Rank.lean) proves that N distinct points in a d-dimensional real inner product space have nonadditive squared distances if N > d + 2. Two extra scalar coordinates turn an additive representation into a family with a diagonal pairing. At most one diagonal coefficient can be zero. The constant coordinate handles that case. The same lifting also gives a bound for signed sums of two squared distance tables.

[Grid](Grid.lean) instantiates Theorem 3 for those sites (Paired.euclidean), then proves GridR1.allOrders directly. It reproduces the original [R1 definitions](../../delacorte/src/R1Defs.lean) under a fresh namespace, matches the integer sum on i < j by a real cast and derives the all-orders theorem without importing its earlier proof. The site count on an n by n grid is N = n². The threshold in Theorem 3 counts individual sites.

## Theorem 4 and planar rigidity

[Paired.theorem4](Geometry.lean) assumes N ≥ 2d + 3, an arbitrary symmetric nonadditive zero-diagonal label table with unequal row sums, and N distinct points in a real inner product space of dimension d whose distances to their arithmetic centroid are not all equal. The site table is their squared distance matrix. Write Z for the sites whose **squared** radius is the mean of the squared radii. If a pair preserves every layout score without preserving both tables separately, then

- |Z| ≥ N − 2d,
- N − |Z| ≤ 2(d − s), where s is the affine dimension of the points of Z.

The second inequality holds with the span of differences from any point in Z. [Center](Center.lean) identifies the zero row effects with Z. [Sharp](Sharp.lean) uses the difference of two inner products on the direct sum of two copies of the space. After anchoring at a point of Z, the pairing is diagonal. The nonzero part is linearly independent, and the zero part spans a totally isotropic subspace. A copy of its first projection with zero second coordinate is disjoint from their combined span, accounting for the second copy of s in the bound.

[Paired.plane](Plane.lean) gives the full equivalence with separate preservation for d = 2 and N ≥ 7. Three distinct points at the same radius already have affine dimension two. There is no assumption about spanning after deleting points. Sharpness constructions are separate.

## Both six-site counterexamples

[Six](Six.lean) verifies both examples with actual coordinates in the real Euclidean plane. [Examples](Examples.lean) reduces the universal quantifier over layouts to exact table and row identities.

* Paired.Six.gcdSix uses the unit regular hexagon. Every row sums to 12. With ordinary gcd weights, (1 2)(3 6)(4 5) on the labels and the identity on the sites preserve Q for all layouts, while changing an off-diagonal gcd.
* Paired.Six.planarSix uses two concentric aligned equilateral triangles of radii 1 and 2. Both tables equal the matrix of squared distances. Their row sums are 21 and 39 in the two layers. Swapping corresponding vertices on both sides preserves Q for all layouts. Either one-sided swap fails, and the distance matrix changes.

These show sharpness of the respective uniform thresholds. The six sites here are unrelated to a six-by-six grid.

## Arbitrarily large sharp examples in each dimension D ≥ 3

[Paired.High.unbounded](Higher.lean) quantifies over D and an arbitrary size lower bound K. It constructs at least max(K, 2D + 3) distinct Euclidean sites. The same squared distance table serves as both weights and distances. It is nonadditive, has unequal row sums and gives genuine compensation. Both one-sided versions fail. Exactly two sites lie outside Z and the affine dimension of Z is D − 1, attaining the second inequality in Theorem 4.

[Directions](Directions.lean) takes antipodal pairs along all coordinate directions in a hyperplane and arbitrarily many additional directions with distinct positive integer slopes in the first two of those coordinates. The radius is chosen after the number N of points is fixed. [Axial](Axial.lean) proves the identities for a centered base of squared radius 5/2 − 9/N and two points v and 2v on a perpendicular unit axis. The permutation exchanges only those last two points.

## Boundary examples for every d ≥ 1

[Paired.Simplex.doubled](Simplex.lean) works in the d-dimensional orthogonal complement of the all-ones vector in real (d+1)-space. Subtract the mean from the coordinate unit vectors, then use these vertices and their doubles. The within-layer squared distances are 2 and 8. The 2d+2 points have unequal radii about their centroid. Simultaneously switching the two layers preserves every layout score, and switching only one side does not. Any order on the finite label type can be used.

The corresponding [Chinese manuscript and finite checks](https://github.com/Magicalliuning/math-research-supplements/tree/a19c2f8578eab78790ec65fd87d774763aca25f0/research-20261229/assignment) were released separately. The arithmetic argument above replaces its two-prime input and special case N = 10. The Lean results do not import the finite checks.

## Checking a fixed pair in quadratic work

[Cost](Cost.lean) formalizes a finite calculation with explicit sharing of row sums, averages, row effects and residual tables. Each scalar arithmetic operation, equality test and Boolean connective costs one. Each sum or conjunction starts with its neutral element. Inputs, constants, reindexing and lookup are free. The branch-free count includes checking both signs and both zero cases on each component. Paired.Cost.cost gives 24N² + 26N + 19 in this model. Paired.Cost.quadratic proves the result is equivalent to the original preservation condition and the count is at most 32N² for N ≥ 4. The model uses exact real operations. It makes no claim about bit complexity or the cost of finding all such pairs.

## Related results and attribution

In the [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a261177.R1.lean), @Abomination81 credits the contest grids and @thehalvo for the passage from fillings to lower bounds. That R1 is a reduction of the extremal problem. Our square-grid R1 is a different statement. [ddanila](https://github.com/ddanila/lefttosolve/blob/f8e0db9143e88294edb8a40b2ca21ef948d97a10/problems/a261177/Symmetry.lean#L43-L53) gives transport by a distance-preserving map. See the [earlier scope and credits](../../delacorte/proof.zh.md) for preceding work on exchanges and particular board sizes. [Sondow, v2](https://arxiv.org/abs/0907.5232v2) records the second Ramanujan prime used in the manuscript. The formal proof only needs Bertrand. [Beslin and Ligh](https://doi.org/10.1016/0024-3795(89)90572-7) study the structure and determinants of gcd matrices. [Alfakih](https://doi.org/10.1007/978-3-319-97846-8_4) discusses spherical and regular Euclidean distance matrices. These are references for context. This search does not establish novelty.

## Kernel replay

[All 23 modules](kernel.txt) passed separate per-module `leanchecker --verbose` replay against their imports after the clean build. To repeat this step, append `--kernel` to the replay command. This checks new declarations with Lean's own kernel. It does not rebuild Mathlib or provide an external review.

Public progress notes for A261177 are [#3313639](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3313638), [#3313918](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3313917) and [#3314321](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3314320). They record partial structural results only.
