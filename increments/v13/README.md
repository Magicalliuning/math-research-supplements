# Mono-unstable solids in Lean · a verified interval and finite packing tests

Liuning Peng · 29 December 2026 · Lean 4

For a full-dimensional convex polytope in Euclidean three-space with uniform volume density, the following test characterizes [mono-instability](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). It uses homothetic copies of the same solid. It works for arbitrary vertex counts, including thirteen. The minimum vertex count remains open here.

## Verified interval and the remaining question

[Ten.lean](Ten.lean) proves $10 \le V_U \le 14$ for the least attainable count defined in [Minimum.lean](Minimum.lean). Both numerical bounds were known. This is a Lean proof under the original strict boundary-maximum and volume-centroid definitions. It does not certify stronger lower bounds proposed elsewhere.

* [Six.lean](Six.lean) gives a short proof of the lower bound of Bozóki, Domokos, Papp and Regős.
* [Mattioni.lean](Mattioni.lean) verifies [Claudio Mattioni's 14-vertex example](https://doi.org/10.5281/zenodo.24286668), using the vertex array from V14_integer.json under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The data are translated by $(242,454,-13)$ so that vertex 6 becomes the cone apex. The vertex order is unchanged. The decomposition, arithmetic certificates and Lean verification are separate work.
* [V13.fourteen_iff](Minimum.lean) equates $V_U=14$ with the two-closed-subsets obstruction for every full-dimensional list of length 13. [V13.thirteen_iff](Minimum.lean) equates $V_U=13$ with that obstruction for every full-dimensional list of length 12 and its failure for at least one such list of length 13.

### Verification of the upper witness

There are 17 tetrahedra with a common vertex at the translated origin. For each opposite triangle define a linear form taking value one on its three vertices and at most one on every input point. For each of the other three barycentric signs, the certificate either checks a half-space on all generators or expresses its normal as a positive multiple of the difference of two supporting forms. A largest supporting form at any hull point then identifies a tetrahedron containing it. Distinct regions meet only on a set of volume zero, since two distinct linear forms agree there.

[Reference.lean](Reference.lean) computes the reference tetrahedron moment by cyclically permuting its four corners and applying change of variables. The same formula transfers by a linear map with determinant weight. [Fan.lean](Fan.lean) adds the resulting integrals. [Facet](Facet.lean), [FanCheck](FanCheck.lean) and [Exact](Exact.lean) justify the integer tests, including exposure of each input vertex and the parent directions. The translated centroid has numerator $(86596222643,164588266532,-4678775626)$ and common denominator $361755324$. The root has index 0. The finite arithmetic in the witness is checked by Lean's kernel.

## Prior work and scope

**Attribution update, 29 December 2026.** [Dr.Jo, Theorems 1.1 and 1.3](https://hexagonmath.org/2612.02973v1) ([Zenodo archive](https://doi.org/10.5281/zenodo.25299959), 16 December 2026) already established the sharp eight-point threshold for the closed Thales tree with the Grünbaum inclusion. That work treats the lower bound in arbitrary dimension at least two and gives planar and spatial examples. The all-direction test here is the same inclusion after centering. The contribution below is an independent Lean proof in three dimensions with different integer data and a check of the change to the actual volume centroid. No priority for the sharp threshold is claimed.

See also [Robert Flassig, v1.3.0](https://doi.org/10.5281/zenodo.25696061) and [the version history](https://github.com/batmanvane/mono-unstable-lower-bounds/releases) for rational certificates and Lean formalization of algebraic steps at eight vertices. The v1.2 correction handles non-strict ascent. The v1.3 release withdraws the best-bound claim. [Kim Mulji's revised paper](https://doi.org/10.5281/zenodo.25693289) treats an eleven-facet mono-unstable solid and an eleven-vertex monostable solid. Neither count is an upper bound of eleven on the number of vertices in this problem.

## Sharp thresholds for the two- and three-level relaxations

[ModelNine.lean](ModelNine.lean) proves that the minimum vertex count is **exactly nine** in each of two relaxations of the centroid condition. Keep the real solid, all its extreme points, an interior reference point $o$ and a unique strict local maximum on the frontier relative to $o$. In a direction $u$, let $a\le b\le c$ be the three lowest projections of distinct vertices, $M$ the highest and $g=u\cdot o$. Impose the selected test in every direction.

| Test | Sharp minimum | Lean theorem in V13.NineModel |
| --- | --- | --- |
| $a+2b+M\le4g$ | 9 | pairSharp |
| $a+b+c+M\le4g$ | 9 | triSharp |

[ModelLower](ModelLower.lean) proves the implications from uniform volume to the three-level test, then to the two-level test. The Lean definitions use existence of sorted levels for each tested vertex. Choosing the smallest distinct levels and testing the highest vertex is equivalent by monotonicity. [RelaxPositions](RelaxPositions.lean) reruns the classification based only on the two-level test. The same 624 integer identities then give a lower bound of nine even with this relaxation.

Both upper bounds are witnessed by the following points with $o=0$.

~~~text
(87,0,0)     (38,43,0)    (11,49,0)    (-11,43,0)    (-26,29,0)
(-32,11,0)   (-28,-6,1)   (-28,-6,-1)  (26,-39,0)
~~~

For every label $r$, the negative of its vector is a convex combination of at most four triple sums of distinct other labels. [The integer data](ModelNine.lean) certify these vector identities, which suffice in all directions at once. The root has index zero. Vertices 6 and 7 share parent 5, and vertex 8 has parent 0. [ModelData](ModelData.lean) translates by $(28,6,-1)$ for integration. In those coordinates the volume centroid is $(3777232,1016016,-101792)/101792$.

**All nine vertices are strict boundary maxima at the actual volume centroid** (V13.NineModel.allActual). The example therefore separates both relaxations from the original problem. It also explains why ruling out nine vertices needs information beyond these one-dimensional inequalities. [PR 271385](https://github.com/lefttosolve2/open-math-agents/pull/271385) and [Peng's ten-vertex calculation](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47) use additional relations among volume partitions. No claim of priority is made.

## A mixed moment test excludes the nine-point example

[Mixed.lean](Mixed.lean) imposes a joint constraint on directions. It uses the actual volume law through [an affine moment identity](WeightedSpace.lean). The final test only involves values of affine functions. The use of a common second moment is related to [PR 271385](https://github.com/lefttosolve2/open-math-agents/pull/271385) and [Peng's split moments](https://hexagonmath.org/2612.01593v1). Here one can cancel the unknown mixed moment without listing tetrahedra.

Use a test consisting of affine $F,G$ and generators $R,A,B$. Require $G$ nonnegative on the generators, $F(A),F(B)\le0$ and $F$ nonnegative on all generators outside $A,B$. Define

$$
C(F,G;o)=\sum_{x\in(R,A,B)} F(x)\big(G(x)+4G(o)\big).
$$

The sum uses the three indicated entries, counting multiplicity. For uniform volume expectation $E_K$ and true centroid $o$, the maximal barycentric weight described below satisfies $20E_K[w_x G]=G(x)+4G(o)$. This follows by integrating $t^3((1-t)G(x)+tG(o))$ from zero to one. Concavity gives $F\ge F(R)w_R+F(A)w_A+F(B)w_B$. Multiply by $G$ and integrate to obtain $C(F,G;o)\le20 E_K[FG]$.

Use two tests for which $F_1G_1+F_2G_2=L$ is affine. Their costs sum to at most $20L(o)$. [MixedGap](MixedGap.lean) verifies the following choice in the translated coordinates of ModelData, with $o=(28,6,-1)$.

| Test | $F$ | $G$ | $(R,A,B)$ by index |
| --- | --- | --- | --- |
| 1 | $3x-y$ | $2x+3y$ | $(0,4,5)$ |
| 2 | $2x+3y-9$ | $339-3x+y$ | $(1,6,7)$ |

Here $L=705x+1008y-3051$. The costs exceed $20L(o)$ by **16,386**. This proves that even checking the three-level inequalities in every direction misses a necessary constraint. The test excludes this reference, with no assertion yet about the full nine-vertex class.

## The exact limit of the one-point support inequality

[Counter.lean](Counter.lean) proves a **sharp minimum of eight for a relaxation**. Use the same full-dimensional hull, all of its actual vertices, and the same strict boundary maximum criterion. Allow a reference point $g$ in the interior if every vertex $x$ and every vector $u$ admit a vertex $y$ satisfying

$$
u\cdot(x-g) \le -3u\cdot(y-g).
$$

The true volume centroid qualifies by [V13.Relax.weaken](ProjectionOnly.lean). [RelaxCore](RelaxCore.lean) repeats the two-mark and three-mark arguments on vectors based at an arbitrary qualifying point. Together with the 19 matrix certificates this rules out every count through seven in the relaxed problem. It needs no volume formula for that direction.

The example has reference point $g=(-400,0,0)$ and vertices in path order

~~~text
(0,0,0)       (-136,188,0)    (-314,248,-14)   (-460,204,-12)
(-536,106,-11) (-540,6,0)     (-496,-62,-1)    (-434,-86,5)
~~~

For each $x$, [Mirrors](Mirrors.lean) and Counter check a convex combination of four vertices representing $(4g-x)/3$. This implies every required directional inequality. It also gives interiority by reflecting any interior point and taking a convex combination with it. Only vertex 0 is a strict maximum relative to $g$.

The actual volume centroid of the same hull is $(-4543463000,1138762984,-49765936)/14611248$. Vertices 0 and 2 both give strict local maxima relative to that centroid. V13.Relax.Counter.sharp proves the relaxed optimum. V13.Relax.Counter.gap verifies the difference on the *same* hull. The example arose from a planar shrinking chain and a search for lifting heights. The Lean proof uses only integer input, the tetrahedron checks and the stated inequalities.

Consequently the single-point inequalities and weak blocking alone cannot prove a lower bound above eight, even with every direction and full dimension imposed. They leave room for a false positive at precisely the first size beyond the seven-vertex obstruction. The finite packing test below retains the additional volume information.

## A second projection level detects this false positive

Order the projections of the actual vertices as $a\le b\le\cdots\le M$, counting distinct vertices even at a tie. Write $g$ for the projection of the **volume centroid**. [V13.Cut.twoLowest](Second.lean) proves

$$
a+2b+M\le4g.
$$

This is a consequence of the usual cone partition from a vertex. Here the proof uses homothetic copies and a rank-one linear map. It requires no face lattice, no generic position and no premise about a triangulation. The earlier [tree filter](../../thirteen-vertices) and [PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492) use related volume-moment bounds.

Subtract $b$ from the linear coordinate, obtaining an affine function $f$. Suppose first that the lowest point $X$ has $f(X)=l<0$ and the highest point $R$ has $f(R)=h>0$. Cut the hull into $L$ and $H$ by the zero plane. Denote their volumes by $p,q$ and their integrals of $f$ by $I_L,I_H$.

* [CutGeometry](CutGeometry.lean) and [CutMoment](CutMoment.lean) give $4I_L\ge pl$. Outside the copy of $L$ shrunk toward $X$ by ratio $t$, one has $f\ge (1-t)l$. This follows by writing a point as a convex combination of $X$ and a point of the hull of the remaining vertices. Integrating on the difference gives $(1-t^4)I_L\ge(1-t)pl$. Let $t$ increase to one. The single-point bound on $H$ gives $4I_H\ge qh$.
* [Shear](Shear.lean) maps $z$ to $z+f(z)(R-X)/l$, fixing the cutting plane and taking $X$ to $R$. Its image of $L$ lies in $H$ and its determinant is $h/l$. Consequently $ph+ql\le0$.
* Adding gives $4(I_L+I_H)\ge(p+q)(h+l)$. [Second](Second.lean) includes the equality cases at the cutting level.

In direction $(-1,8,-8)$ the eight-point integer example has $a=-294$, $b=0$, $M=2410$ and reference projection $400$. The excess of the left side over four times the reference projection is 516. V13.Cut.cutsOffExample checks exclusion even without specifying the two minimizing labels. This excludes this particular reference point. It does not exclude all eight-vertex solids.

## Three lowest levels without a triangulation

[ThreeLowest.lean](ThreeLowest.lean) proves the classical cone bound directly from uniform volume. If $a,b,c$ are the three lowest vertex projections in a given direction and $M$ the largest, the centroid projection $g$ satisfies $a+b+c+M\le4g$. It allows ties. The proof below does not need any decomposition of the hull. The inequality itself is used in earlier work including the [tree filter](../../thirteen-vertices).

For $P$ in the solid $K$, let $w_P(y)$ be the largest coefficient $s$ such that $y=sP+(1-s)z$ for some $z$ in $K$, with $0\le s\le1$. [Fibre](Fibre.lean) and [Coefficient](Coefficient.lean) show that this is a nonnegative concave function with average $1/4$. Indeed the superlevel sets are contracted copies, and the average is the integral of $t^3$ from zero to one. A nonnegative integrable concave function $F$ therefore has mean at least $F(P)/4$, by evaluating concavity in the maximizing representation of each $y$.

Shift the projection by $c$ and call it $f$. Let $A,B$ attain the two lowest levels. The function $F=f-f(A)w_A-f(B)w_B$ is concave and nonnegative on every generator, hence throughout the hull. Apply the previous estimate at a top vertex, using $F\ge f$, and integrate the two weights. The result is [V13.Weight.pairLoss](Triple.lean). Unlike a single projected mean test, the coefficient functions are defined on the actual solid and can be integrated against further functions.

## Test

Let the vertices be distinct and exhaust the extreme points of their convex hull $K$. Use any finite collection $s$ of pairs $(a,t)$ with $a\in K$ and $0<t\le 1/2$ such that the closed sets $(1-t)a+tK$ are pairwise disjoint.

For a proposed parent $y$ of a vertex $x$, set $u=y-x$. Choose a vertex $z$ minimizing $u\cdot z$ and put $f(w)=u\cdot(w-z)$. Keep the arrow if

$$
\sum_{(a,t)\in s} t^3\big((1-t) f(a)+t f(x)\big)\le f(x).
$$

Ties of minimizing vertices give the same test. Ignore self-arrows when counting parents.

* [exactGraph](Simultaneous.lean) proves that **one finite packing** recovers the entire true weak blocking graph. Every packing keeps every true arrow, including zero directional derivatives.
* [criterion and reduction](Main.lean) prove that a solid has exactly one strict boundary maximum of distance to its volume centroid if and only if **every packing** leaves at most one vertex without a parent. Parent choices may depend on the packing.
* [fixedMap](Main.lean) covers any fixed parent map and root, including all path placements and branching trees. Every off-root parent must be distinct from its child.

A single packing with two parentless vertices therefore rules out a proposed solid. No upper bound on the packing size or finite universal list of packings is proved. There is no exclusion of a whole thirteen-vertex tree type in this result.

## Why this works

Write $G$ for the volume centroid. The arrow is genuine precisely when $f(G)\le f(x)$. On a copy of scale $t$, the integral of $f$ divided by the volume of $K$ is $t^3((1-t)f(a)+tf(G))$. For $f(G)\le M=f(x)$, add the constant $M-f(G)$ to $f$ and integrate the resulting nonnegative function over disjoint copies. This proves the displayed inequality.

If $f(G)>M$, subtract $d=(f(G)-M)/2$ instead. The shifted function has mean $M+d$, and its integral on each copy divided by the original volume is bounded above by the corresponding summand since $t\le1/2$. [Vitali covering](Cover.lean) supplies a countable disjoint family covering almost all of $K$, including the case of centers on the boundary. A sufficiently large finite subfamily violates the inequality. The same family works for all finitely many false arrows by convergence of the integrals. [Blocking.lean](Blocking.lean) proves that a genuine step to a different parent strictly increases squared radius. A farthest vertex must therefore be the unique exception when only one is allowed.

## A single test for every count up to thirteen

[Cuts.lean](Cuts.lean) removes the need to prescribe the extreme points or even require distinct labels. Give any list of 13 points whose convex hull has nonempty interior. Retain arrows as above, including arrows between coincident positions. Call a nonempty subset of labels closed if no retained arrow leaves it.

**V13.excludeThrough13.** No solid with at most 13 vertices is mono-unstable if and only if for every such list there exists a finite packing, with all ratios at most one half, leaving two disjoint closed subsets. The same equivalence works with any label count in V13.atMost.

For the forward implication, choose the packing that recovers the true graph. Each strict maximum gives a closed subset consisting of all its labels. For the reverse implication, a farthest label in any closed subset must be a strict maximum, since movement to a different blocking position increases the squared radius. The subset also contains every other label at that position. Thus two disjoint closed subsets give two distinct maxima, even when the list has repetitions. An arbitrary shorter list of extreme points can be padded by repeating labels. Conversely the extreme points of any generating list give the same convex hull and their number cannot exceed the list length.

This reduces the lower-bound problem without relying on the proposed twelve-vertex exclusions. It does not exhibit the required packings for all lists.

## Uniform central-section bounds

Let $r$ be the unique unstable vertex and $G$ the volume centroid. The central plane through $G$ perpendicular to $r-G$ must contain a point of $K$ at distance at least $0.3695\,\|r-G\|$ from $G$ whenever there are at most thirteen vertices. This is [V13.thirteen](Section.lean), with no tree assumption. The name refers to the size cap.

For an actual weak blocking path with all thirteen vertices, index along the path from the nearer end and let $k$ be the distance of the root from that end. [V13.pathRadius](Section.lean) gives the following lower bounds on the same radius divided by $\|r-G\|$. The decimals are exact rationals.

| $k$ | Maximum depth | Lower bound |
| --- | --- | --- |
| 0 | 12 | 0.3695 |
| 1 | 11 | 0.3730 |
| 2 | 10 | 0.3772 |
| 3 | 9 | 0.3825 |
| 4 | 8 | 0.3893 |
| 5 | 7 | 0.3981 |
| 6 | 6 | 0.4104 |

The same bounds apply to branching trees with the indicated height cap by V13.fromHeight. They exclude a family of narrow sections at every path placement. They do not exclude all realizations of any of the seven paths.

[Support](Support.lean) obtains the dimension-three centroid support bound by letting the scale of a single copy tend to one. With $G$ as origin, this gives a vertex $y$ with $r\cdot y\le-\|r\|^2/3$. The first step out of the root has nonnegative axial projection. At a crossing into the negative half-space, the edge segment meets the central plane at a point $C$ which can replace the predecessor in the blocking inequality. [Chain](Chain.lean) gives a walk from $C$ to $y$ of length at most the height minus one, allowing repeated steps.

[Reach](Reach.lean) uses completion of squares to propagate quadratic upper bounds on $-r\cdot y$ backward. [Coefficients](Coefficients.lean) supplies the rational multipliers and proves the inequalities directly in Lean. The underlying support idea is related to earlier path estimates in [0thomas's interval proposal](https://github.com/lefttosolve2/open-math-agents/pull/375363). This calculation uses no numerical optimizer or excluded-tree list as a premise.

## A direct Lean proof of the known lower bound seven

[Six.lean](Six.lean) proves `V13.lower {n : ℕ} (h : attainable n) : 7 ≤ n`. This recovers the numerical lower bound of [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) by a short-tree argument. It uses neither a face-lattice classification nor an external certificate verifier. Stronger numerical bounds have been proposed, including by [Peng](https://hexagonmath.org/abs/2612.01593) and [0thomas](https://github.com/lefttosolve2/open-math-agents/pull/375363).

Here is the geometric obstruction in [Short.lean](Short.lean). Use centroid-relative coordinates. Write $A \to B$ if $A\cdot B\ge\|B\|^2$. A walk of length at most three from $B$ to $T$ satisfies both bounds

$$
-u\cdot T \le a\|B\|^2-b u\cdot B+c\|u\|^2,
\qquad
(a,b,c) \in \{(21/40,3/4,21/40),(45/64,3/8,1/5)\}.
$$

Take $R\to A\to B$ with $R,B$ nonzero. The vertices cannot all be covered by $R$, direct children of $A$ and walks of at most three steps from $B$. Indeed, seek an opposite vertex for $B$, with projection on $B$ at most $-\|B\|^2/3$. The first bound rules out the three-step group. A direct child would force $25\|B\|^2\le9\|A\|^2$ by completing the square, and the second bound then rules out an opposite vertex for $A$. If $R$ is opposite, use $u=R+B$. The two steps imply $35\|B\|^2-9\|R\|^2\le42R\cdot B$. The second bound now rules out the opposite projection required by the vertex $R$ in direction $u$.

The first three-step bound requires a chain of four strict radius drops from some vertex $a$ through $b,c,d$ to $e$. Use the obstruction with $R=A=a$ and $B=b$. There must be an extra vertex $f$ outside the three groups. If at most six vertices exist, it is the only spare vertex. If $f$ is the root, the parent of $a$ has to be $f$ and the triple $(f,a,b)$ covers everything. Otherwise only $e$ can be its parent and $(a,b,c)$ covers everything. Each case contradicts the obstruction.

## Two overlapping three-step neighborhoods

[Escape.lean](Escape.lean) proves that for any two marked generators $A,B$ of a full-dimensional hull, with volume centroid taken as the origin, $A$ nonzero and $A\cdot B\ge \|B\|^2$, some generator lies outside the union of the two sets reachable in at most three steps from the marks. This holds with arbitrary intermediate points of the solid. Apply the opposite-projection inequality to $A$ in direction $A+B/4$ and use two quadratic certificates, one per mark.

[Deep.lean](Deep.lean) deduces that a mono-unstable solid with at most eight vertices must have a vertex unreachable within four weak steps from the root using vertices. Otherwise there is a shortest four-step path. Using its first two points as the marks forces a second shortest four-step path. A shared non-root vertex would give a shortcut or put the second endpoint within three steps of the first child. The two paths would require at least nine vertices. This is a formal partial result. Earlier work, including [PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492), proposes more general height exclusions.

## Seven vertices would force a six-step path

[Fork.lean](Fork.lean) gives a three-mark test. Given $R\to A\to B$ with $R$ nonzero, some generator lies outside the union of one-step descendants of $R$, three-step descendants of $A$ and three-step descendants of $B$. There is no size limit on this test. For $25\|A\|^2\le11\|R\|^2$, use direction $R+2A$ and a four-step certificate at $A$. Otherwise use $A+B/4$ and two completed squares to bound direct descendants of $R$.

[Long.lean](Long.lean) proves V13.depthSix. In a mono-unstable solid with at most seven vertices, at least one vertex cannot be reached from the root within five weak steps. If all vertices were reachable in five steps, take a shortest five-step path and apply the three-mark test to its first three vertices. Only one extra vertex is available. A predecessor that would reach it within five steps must give one of the forbidden walks. This leaves the six-step chain to examine and by itself does not raise the numerical lower bound.

## An integer certificate for the seven-vertex chain

[Eight.lean](Eight.lean) proves V13.noSeven and V13.intervalEight. This finishes the last case remaining from V13.depthSix. A shortest six-step walk exhausts seven vertices in strictly decreasing order of radius. Number the corresponding centroid-relative vertices $X_0,\ldots,X_6$.

For $u=X_0+X_2$, some $j$ satisfies $u\cdot(X_0+3X_j)\le0$. For $w=X_2+X_4-X_5$, some $k$ satisfies $w\cdot(X_2+3X_k)\le0$. These follow from the one-point centroid inequality. The six steps give $X_i\cdot(X_i-X_{i-1})\le0$ for $1\le i\le6$.

[GramSeven.lean](GramSeven.lean) handles $j=0,1,2,3,4$ using only the first direction. For $j=5,6$ it uses the second direction as well and handles all seven choices of $k$. Each of the 19 cases gives a nonnegative integer combination of the required nonpositive forms equal to a sum of squared norms with a strictly positive coefficient on $\|X_0\|^2$. [Gram.lean](Gram.lean) checks the full symmetric matrix identity and derives the contradiction. The factor of two in the symmetric matrix convention occurs on both sides.

The search used Clarabel and rational completion of squares. Only the integer certificates enter the theorem. This gives a formal proof of a known interval. For other routes to the same or stronger numerical bounds see [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843), [PR 323083](https://github.com/lefttosolve2/open-math-agents/pull/323083) and [PR 298458](https://github.com/lefttosolve2/open-math-agents/pull/298458).

## Three possible placements at eight vertices

[Positions.lean](Positions.lean) proves V13.Chart.three. A hypothetical eight-vertex example has a labeling with steps $0\to1\to2\to3\to4\to5\to6$, starting at the unstable vertex, and an additional step to vertex 7 from **0, 5 or 6**. This is a necessary condition. The theorem imposes no adjacency condition on the steps. It proves existence of a labeling and does not assume a list of trees.

The proof first extracts a shortest five-step path. The three-mark test requires another vertex outside its first three neighborhoods. Using the two available extra labels gives either a six-step path and a leaf or a five-step and a two-step arm at the root. For $R\to A\to B$, apply the two-lowest projection inequality along $R+B$. The quadratic estimates rule out covering all vertices by two-step neighborhoods of $R$ and $B$ with a single additional three-step descendant of $B$. This disposes of the five-plus-two case. The version with one predecessor of $R$ then excludes four leaf placements on the six-step path.

This is a step toward formalizing stronger known lower bounds. It does not yet rule out eight vertices or narrow the verified interval above.

## Excluding the last three eight-vertex patterns

[Nine.lean](Nine.lean) proves V13.noEight, V13.intervalNine and V13.nineOfSolid. The lower bound now uses more than the all-direction one-point relaxation. The statement of [Positions](Positions.lean) permits one of three types, with the extra vertex a child of 0, 5 or 6. All three are impossible for the volume centroid.

Given an integer combination $u$ of the centered vertex vectors and a vertex $X_r$, choose the two lowest levels, say at $j$ and $k$. Order the indices by label so $j<k$. The following two quantities are simultaneously nonpositive by V13.Cut.pairNecessary.

$$
u\\cdot(X_r+X_j+2X_k),\\qquad u\\cdot(X_r+2X_j+X_k).
$$

This gives a finite case split independent of the actual position of the supporting plane. [OrderedPairs](OrderedPairs.lean) checks coverage of all 28 pairs. [Axes](Axes.lean) explains the two new constraints and connects the three types to the original problem. Starting with $r=0$ and $u=X_0+X_2$, repeat with a different direction wherever the current constraints do not give an immediate contradiction.

| Parent of vertex 7 | Split nodes | Leaves | Main file |
| --- | --- | --- | --- |
| 0 | 15 | 406 | [Sum0](Sum0.lean) |
| 5 | 4 | 109 | [Sum5](Sum5.lean) |
| 6 | 4 | 109 | [Sum6](Sum6.lean) |

Each leaf in the Rows files checks a nonnegative integer combination of the current forms against a sum of squared norms with a positive multiple of the squared root radius. The check uses the same Gram identity as in the seven-vertex argument. The SDP search only supplied candidate directions and multipliers. The 624 exact identities and 23 splits require no external program at replay time. This is a formal verification of a known numerical interval. For prior numerical bounds see also [PR 243436](https://github.com/lefttosolve2/open-math-agents/pull/243436).

## A depth-four exclusion through nine vertices

[Height.lean](Height.lean) uses the three-lowest inequality directly. With unit root radius, negative projection along the root is at most $16/45$ after at most four steps and $113/400$ after at most three. Since $2(16/45)+113/400<1$, any four-step cover needs three distinct vertices beyond the three-step neighborhood. But the two-mark argument already forces two four-step paths disjoint outside the root. With at most nine vertices these exhaust the list, leaving at most two possible endpoints. Theorem V13.nineDepth proves that a vertex beyond four steps is necessary at nine vertices. This is a formal partial case of the height obstruction discussed in [PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492).

## Common-apex tetrahedral decomposition in Lean

[PullInt.lean](PullInt.lean) proves V13.Partition.apexDecomposition for any finite generating list whose convex hull has nonempty interior in real Euclidean three-space. Designate any label as the apex. There is a finite collection of affinely independent four-label subsets containing this label. Their tetrahedra have positive volume, their union is exactly the hull, and any two meet in the hull of their common labels. Distinct cells overlap only on null sets. The same collection works in the integral formula for every integrable real function.

This formalizes classical geometry. For background on the lexicographic method see [Recovering Lexicographic Triangulations](https://arxiv.org/abs/1711.06699). The proof here maximizes the coefficient of the chosen generator first and breaks ties by maximizing the remaining coefficients in sequence. [LexWeights](LexWeights.lean) uses compactness of the representation set. [LexCells](LexCells.lean) transfers optimality to representations on a smaller support. A nontrivial affine dependence would give two opposite feasible perturbations, contradicting lexicographic maximality. [Pull](Pull.lean) proves the apex condition in the interior and passes from almost-everywhere coverage to exact coverage by closedness. In particular the theorem does not assume a supplied face list, a general-position condition or a precomputed triangulation.


## Actual volume weights for simultaneous first and second moments

[Moments.lean](Moments.lean) derives the fan identities used by [NotoriousPyro](https://github.com/lefttosolve2/open-math-agents/pull/271385), [Peng](https://hexagonmath.org/2612.01593v1) and [0thomas](https://github.com/lefttosolve2/open-math-agents/pull/351492) from the volume integral in three dimensions. No triangulation or moment assumptions are required beyond the full-dimensional hull. For a fixed apex use the cells above and put $p_T=\operatorname{vol}(T)/\operatorname{vol}(K)$. These are positive and sum to one. For affine $f,g$, let $S_T(f)$ denote the sum of the four values of $f$.

$$
\sum_T p_T S_T(f)=4 f(G),\qquad
\sum_T p_T [S_T(f) S_T(g)+S_T(fg)]=20 E_K[fg].
$$

The same weights work for all functions. In particular, changing the apex changes the cells but preserves the normalized mixed moment. The proof in [SimplexWeights](SimplexWeights.lean) identifies the maximal coefficient on each cell with its unique barycentric coordinate. The weighted integration formula then gives both identities. This proves the geometric premise of a class of certificate arguments. A certificate for each remaining tree is a separate problem.

## A tetrahedron and one more point

[Compare.lean](Compare.lean) proves the volume comparison used in [the earlier ten-vertex calculation](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47) and [PR 298458](https://github.com/lefttosolve2/open-math-agents/pull/298458) by changing the apex. Take a full-dimensional tetrahedron $S$ and any point $q$ in a compact convex three-dimensional body $K$ containing $S$. For $t=\operatorname{vol}(S)/\operatorname{vol}(K)$, there are nonnegative coefficients on the four corners with

$$
\sum_i a_i=1,\qquad \sum_i b_i=1-t,\qquad
t q=\sum_i (a_i-b_i)v_i.
$$

The proof uses only the common first moments of five-point decompositions. [Omission](Omission.lean) records how much of each decomposition omits a given label. In a list of five points these five numbers sum to one, and their weighted point is independent of the apex. Some decomposition must contain $S$. Otherwise all these vectors of weights would be supported on the four affinely independent corners. They would all be equal, but each corner has zero omitted weight in its own decomposition. This contradicts the sum. Subtract the weights from a decomposition containing $S$ from those of the fan with apex $q$, then rescale to the ambient volume. No assumption about which facets are visible is needed. This supplies a geometric lemma for the exceptional tree numbered 114 in the earlier calculation. The certificate for that tree is verified below.

## A two-apex reduction with one exceptional tetrahedron

[RadialMean](RadialMean.lean) sums the mixed-moment formula over an orthonormal basis. [FanAdjustment](FanAdjustment.lean) gives V13.Partition.compensated, which turns local inequalities for four-label subsets into a global inequality. The quantities here match the two-fan setup of [Peng's earlier certificate](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47). All coordinates below are relative to the volume centroid.

For a cell $S$ put $v_S=\sum_{i\in S}v_i$ and $J(S)=\|v_S\|^2+\sum_{i\in S}\|v_i\|^2$. In a fan with apex $r$, require a lower bound $A$ on $2d\cdot v_S+2tJ(S)$ for every four-set containing $r$. For another apex $p$ use a lower bound $B$, direction $e$ and parameter $-t$. Then $A+B\le0$ by averaging over the actual cells. The radial second moments cancel.

One may also add $2z\cdot v_q-D$ to the first expression only at a specified four-set $T$ containing $r$. If every corner of $T$ satisfies $D\le 2z\cdot v_i\le-C$, then $A+B+C+D\le0$. Indeed, when $T$ is present the preceding five-point comparison bounds its weighted correction by $-C-D$. When absent its correction vanishes, which suffices since $C+D\le0$. No assumption about the realization of the special four-set is needed.

## A complete check of the exceptional nine-label tree

[HardMain.lean](HardMain.lean) proves V13.Hard.shortLong for the word 00234567, tree 114 in [the 2026-12-12 certificate](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47). The centered root has two arms, one of length one and one of length seven. The result uses the actual uniform-volume centroid and weak steps. The root must differ from the centroid. No face graph is assumed.

The coefficient source is the earlier public run.py, SHA-256 `078bcdb44de42cd8d795bcb409ce84071d0d29f2c880f1267d4f3626d160d102`. [HardData](HardData.lean) specifies the two apices 0 and 2, the special four-set {0,6,7,8}, the outside label 3, the matrices and directions. [SortedSets](SortedSets.lean) verifies that each fan's 56 possible four-sets are covered. The Hard00 through Hard20 modules verify the 112 local matrix inequalities, eight corner inequalities and the final strictly positive sum. The identities were converted into integer sums of squared norms and checked by the kernel. [Dual](Dual.lean) connects these checks to the geometric inequality. This takes care of one exceptional tree in the earlier lower-bound calculation. It does not establish that lower bound on its own.

## Formal coverage of all nine-label blocking trees

[Census](Census.lean) proves a conditional reduction of the nine-vertex exclusion to the 23 explicit parent maps in [TreeWords](TreeWords.lean). The remaining predicate is a conjunction of 23 named rejection tests. This step alone does not certify the numerical lower bound ten.

The coverage argument is internal to Lean. Start with the root. Among labels not yet placed take a farthest one. A true blocker is strictly farther, so it must already be placed. Attach this new label to the chosen parent. [Registry](Registry.lean) proves the extension and transport rules. The Extensions modules check the root-preserving permutations for every attachment to a smaller representative. This handles all tie orders, since weak blocking of distinct vertices strictly increases the squared radius.

At size nine the Terminal files handle 191 entries by depth, 54 by the three-mark test, 17 by two projection levels, and one by the exceptional matrix argument. The remaining 23 correspond to the earlier numerical data. The proof only needs coverage and does not rely on an external isomorphism oracle or the numerical count of representatives.

## Eight one-fan cases

[SingleNine.lean](SingleNine.lean) reduces the preceding list from 23 tests to 15. The eliminated entries are 47, 84, 102, 109, 141, 142, 215 and 262 in the ordering of the original nine-label data. For each, one integer direction gives a positive projection of every four-corner sum through the root. Lean checks all 448 local forms by sums of squared norms, then uses the vanishing averaged first moment. The coefficients are from [the same earlier verification](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47). The remaining two-fan conjunction is explicit in V13.Registry.dualCases. At this stage V13.Registry.dualTen is still conditional on that conjunction.

## Two-fan certificates on nine labels

The first five two-fan files verify five of the preceding fifteen statements. Each uses two groups of 56 four-set checks and one positive global sum. The [112](C112Result.lean), [113](C113Result.lean), [209](C209Result.lean), [210](C210Result.lean) and [253](C253Result.lean) results each give V13.Registry.reject for their stated parent maps. Input coefficients are from [Peng's earlier calculation](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47). Verification of these particular maps does not suffice for the whole nine-vertex exclusion.

The next five proofs cover [254](C254Result.lean), [272](C272Result.lean), [273](C273Result.lean), [279](C279Result.lean) and [280](C280Result.lean) by the same procedure. They add 565 checked forms. The uncovered members of the conjunction at this stage are 281 through 285.

The final five results cover [281](C281Result.lean), [282](C282Result.lean), [283](C283Result.lean), [284](C284Result.lean) and [285](C285Result.lean). All 15 two-fan tests are now proved. [Ten.lean](Ten.lean) assembles them as V13.Registry.dualComplete and discharges the remaining hypothesis of V13.Registry.dualTen. The total number of checked forms for the 24 matrix cases on nine vertices is $8\cdot56+15\cdot113+121=2264$.

## The lower bound of ten for uniform solids

[V13.noNine](Ten.lean) excludes nine actual vertices. The earlier [lower bound of nine](Nine.lean) rules out all smaller counts. V13.intervalTen uses both proofs and Mattioni's upper witness. [TenFullAudit.lean](TenFullAudit.lean) checks the type with the assumptions expanded to a list of distinct points exhausting the extreme points of its convex hull, nonempty interior, the normalized volume integral and the unique strict local maximum on the frontier. No numerical search or tree census is assumed.

This is a formalization of a known numerical bound. See [NotoriousPyro's earlier moment method](https://github.com/lefttosolve2/open-math-agents/pull/271385) and [Peng's earlier integer certificate](https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47). The leaf-extension argument, geometric reductions and Lean replay were developed separately. The matrix data for the remaining types come from the latter source.

## Multiple projections and several tetrahedron comparisons

[MultiMoment.lean](MultiMoment.lean) allows a finite family of linear maps on three-space, including singular projections. For each apex and map, form the same expression as in the two-apex test on the transformed centered vectors, with separate directions and scalars. At a fixed apex, sum over maps **before** bounding the result below on each four-set. If each map's scalars sum to zero over the nonempty family of apices, the resulting strict lower bounds must have negative sum. The proof uses the original spatial fractions for every map. No blocking condition on individual projected steps is assumed.

[AdjustMany.lean](AdjustMany.lean) allows several simultaneous five-point comparisons on the distinguished fan of a radial test, each with its own four-set and outside label. [Pivot.lean](Pivot.lean) supplies a kernel-checkable integer elimination criterion for positivity after adding nonnegative step forms. [GeometryAudit.lean](GeometryAudit.lean) checks the resulting theorem types and axioms. The motivating ten-label tests are in [Peng's earlier paper](https://hexagonmath.org/2612.01593v1). These general lemmas do not yet verify that numerical enumeration.

## A normal form with at least three tight steps

Fix any parent map and root. Put $x_i=v_i-G$, $d_i=v_i-v_{p(i)}$. An off-root step is allowed if $x_i\cdot d_i\le 0$ and tight if equality holds. In the following test the input is always the full list of distinct extreme points of a full-dimensional solid, and $G$ always denotes its uniform volume centroid.

**Equivalence.** Existence for that rooted map is unchanged upon requiring at least three tight steps and the following finite condition. For each tight step choose either $x_i$ or $d_i$. Every such selection must span three-space. The stronger conditions hold for a suitable invertible linear image of any witness, retaining every original tight step. They need not hold for the original coordinates.

* [Stretch.lean](Stretch.lean) proves transformation of the hull, true extreme points, nonempty interior and volume centroid. For $u\ne0$ and $t\ge0$ an invertible stretch realizes the inner product $x\cdot y+t(u\cdot x)(u\cdot y)$.
* [Stops.lean](Stops.lean) proves some off-root step has $(u\cdot x_i)(u\cdot d_i)>0$. Orient $u$ so the root has nonpositive projection. On the positive side choose a vertex of greatest radius. Its parent is strictly farther, so it lies on the nonpositive side. The positive side is nonempty by interiority of the centroid.
* [Saturate.lean](Saturate.lean) maximizes the set of tight steps by inclusion among linear images preserving the given steps and all original equalities. If every currently tight pair had zero product along some $u\ne0$, stretch until the first new equality. The stopping time is the positive minimum of $-x_i\cdot d_i/((u\cdot x_i)(u\cdot d_i))$ over positive products. No old equality is lost.
* [TightSpan.lean](TightSpan.lean) proves the finite test equivalent to absence of such a common zero. A failed selection has a nonzero orthogonal direction. Conversely a common zero allows one orthogonal choice at each pair. Spanning forces at least three indices. The reverse implication to mono-instability uses the weak steps directly.

V13.Orbit.fixed handles a prescribed rooted tree. V13.Orbit.exactCount gives the equivalence for the original problem at any count. V13.Orbit.allPaths specializes simultaneously to the seven root positions on a thirteen-vertex path and retains the section bounds above. This normalization does not exclude any of the seven cases on its own. It is independent of the external residual tree lists. See [StretchAudit](StretchAudit.lean) for the definition and axiom checks. The idea of testing changes of metric on a fixed solid is related to earlier affine-orbit computations. No priority claim is made.

## Maximizing volume at fixed root radius

[MaxMap](MaxMap.lean) and [Optimum](Optimum.lean) prove a second normalization for any prescribed rooted parent map. Center the labelled points at the volume centroid and let $R$ be the root radius. Among linear maps preserving the step inequalities and sending all centered points into the closed ball of radius $R$, maximize the absolute determinant. The admissible set is closed. The hull of the centered vectors contains a ball of some radius $a>0$, so the operator norm is at most $R/a$. The identity is admissible. Therefore the maximum exists and is at least one, and the maximizing map is invertible.

After passing to this image, no further linear map preserving the steps and the ball bound at the new root radius can increase volume. This follows by composition. Every non-root vertex lies strictly inside that ball. This normalization and the preceding spanning test are separate existence results. Simultaneous attainment is not assumed.

## A signed test for tight steps in every direction

With the determinant normalization above put $R=x_r$ and $C(u)=\|u\|^2\|R\|^2-3(u\cdot R)^2$. Then for every $u$ with $C(u)\ne0$ there must be a tight step $i$ satisfying

$$
C(u)(u\cdot x_i)(u\cdot d_i)>0.
$$

This covers both a positive-product requirement in the transverse plane and a negative-product requirement on the root axis. The transition directions $C(u)=0$ are left unrestricted. In [Signed](Signed.lean) and [SignAudit](SignAudit.lean) imposing this test preserves existence for each parent map and each actual vertex count. It is a necessary condition in a suitable linear image, with no assertion that a given input has this property without a change of coordinates.

For the argument take $a=C(u)$ and choose $b$ strictly between $a(u\cdot R)^2/\|R\|^2$ and $a\|u\|^2/3$. Apply $L_t=(1-t b)(I+t a uu^T)$. [Deform](Deform.lean) proves directly from polynomial identities that the determinant increases above one and the root moves strictly inside its old radius for all sufficiently small $t>0$. The non-root vertices already have strict radius gaps. Each strictly allowed step persists by continuity. On a tight step the new slack is exactly

$$
-(1-tb)^2 t(2+t a\|u\|^2) a (u\cdot x_i)(u\cdot d_i).
$$

If all these signed products were nonpositive the perturbation would be admissible, contradicting maximality. The proof uses finiteness to choose a common range of perturbations. This does not assume that equality in a step is itself a strict maximum.

## Three coordinate views and equal volume can miss the equilibrium count

[CloudView.lean](CloudView.lean) gives a counterexample on **thirteen actual vertices**. The two full-dimensional solids have the same volume and identical vertex multisets in the three coordinate-plane projections. The permutation matching the labels can depend on the omitted coordinate. In particular the projected vertex values match for every direction in the union of these planes. In all directions, including oblique ones, the **vertex** sums and mixed second moments agree. Yet both the uniform-volume centroid and the number of strict boundary maxima differ.

| Data | Volume centroid times 15,000 | Unstable vertex indices | Count |
| --- | --- | --- | --- |
| [A](CloudA.lean) | $(-58548,-110652,120)$ | 4, 5, 8, 9, 11 | 5 |
| [B](CloudB.lean) | $(-55326,-117096,-120)$ | 3, 4, 5, 7, 9, 10, 11, 12 | 8 |

The first four vertices implement a parity switch on a rectangular box. Nine vertices are common to both lists. Each volume computation uses 17 tetrahedra. [CloudCount](CloudCount.lean) identifies the exact set of maxima using the strict test on the whole frontier. The finite arithmetic is checked by the kernel. The search used SciPy to propose examples. It is unnecessary for verification.

This tests information lost by ignoring the common labelling across projections. It does not claim equality of the projected volume measures or of the full projected vertex multisets in every oblique direction. Neither example is mono-unstable. For background on switching components see [Dulio and Frosini](https://doi.org/10.1007/s10851-022-01093-z). The counterexample design was motivated by testing whether equal observed statistics determine a target, as in a separate study of the protocol definitions in [OpenAI Math, group 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md). No arithmetic-cohomology theorem or external Lean dependency is used here.

## A real duality lemma for the perturbation inequalities

[RealDual](RealDual.lean) proves the homogeneous Farkas implication for any finite family of real linear forms on a real vector space. If all inputs with $f_i(x)\le0$ also satisfy $b(x)\le0$, then $b$ is a nonnegative linear combination of the $f_i$. The induction removes one constraint at a time. When the removed form can be strictly negative on the feasible set, one can choose its multiplier by bounding ratios on either side of zero. Otherwise its negative is already implied by the remaining constraints. Restricting those constraints to its kernel gives a representation modulo that form, and the representation of its negative corrects any negative multiplier.

This is a standard theorem, formalized here for use with the real coordinates of a volume-maximizing solid. The interest in sparse certificates was motivated by [OpenAI Math, group 380](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/380.md). This proof uses neither a rational-input assumption nor an external LP implementation. The statement alone has no sparsity bound.

## A necessary inequality for all symmetric matrix perturbations

[MetricStep](MetricStep.lean) and [Tangent](Tangent.lean) extend the signed rank-one test. For a determinant-maximizing representative and **every** symmetric real matrix $H$ satisfying $x_i^T H d_i\le0$ on every tight step,

$$
\operatorname{tr}(H)\|R\|^2-3 R^T H R\le0.
$$

Subtract $(R^T H R/\|R\|^2)I$ from $H$. This keeps all tight tests unchanged and makes the root variation zero. For sufficiently small $t>0$ the metric $I+tH$ for the adjusted matrix is positive semidefinite. A real matrix factor realizes it exactly, so a zero first variation on a tight step cannot cause a second-order failure. All strict constraints persist by continuity. A positive adjusted trace would make the squared determinant of this factor larger than one by the cubic determinant identity. [MetricAudit](MetricAudit.lean) prints the types and dependencies.

## At most five tight steps carry one identity in all directions

[FiveCount](FiveCount.lean) proves an equivalent restriction of the search for **each fixed parent map**, for all vertex counts and for the seven thirteen-vertex paths. With the notation above, there is a linear image preserving the root and the parent map with a subset $S$ of at most five tight steps and nonnegative real weights $q_i$ such that

$$
\|R\|^2\|u\|^2-3(u\cdot R)^2
=\sum_{i\in S} q_i (u\cdot x_i)(u\cdot d_i) \qquad\text{for every } u\in\mathbb R^3.
$$

The same subset and weights work for all directions, including the zero set of the left side. This bounds the number of terms needed in the identity, not the total number of tight steps. The condition on the right of V13.Orbit.countFive includes the actual weak blocking inequalities and the full-dimensional extreme-point test. Given such a witness, those inequalities directly recover mono-instability at the volume centroid.

[Frame](Frame.lean) works on symmetric matrices with bottom-right entry zero. Subtracting a scalar multiple of the identity has no effect on either the trace objective or the tight step tests. Thus the problem has five variables. Apply real homogeneous duality to the perturbation inequality. [Thin](Thin.lean) removes a linearly dependent coefficient by the minimum positive-denominator ratio until the remaining forms are independent. This proves the cardinal bound without numerical rank assumptions. Substitute $uu^T-u_3^2 I$ to obtain the displayed identity. V13.Orbit.stressSigned recovers the earlier directional test. The path theorem also retains the previously proved central-section estimates. No completeness assumption on any external tree list is needed.

## Converse and global optimality

[Optimality.lean](Optimality.lean) proves V13.Orbit.maximal_iff. For a full-dimensional solid with all extreme points labelled and a valid rooted parent map, the five-term identity is **equivalent to global determinant maximality** at the current root radius. In particular no local optimality assumption is hidden in the converse.

For any matrix $A$ preserving the weak steps, apply the identity to its three rows and sum. The step terms give

$$
\|A\|_F^2\|R\|^2\le 3\|AR\|^2 .
$$

This also applies when $A$ is singular. If $\|AR\|\le\|R\|$, then $\|A\|_F^2\le3$. [DetBound.lean](DetBound.lean) proves the row determinant inequality by the vector product identity and Cauchy–Schwarz. The arithmetic-geometric mean inequality on the three squared row norms then gives $|\det A|\le1$. The forward implication is the perturbation and sparsification result above.

## A complete six-step certificate of failure under changes of metric

For a fixed full-dimensional vertex list $v$, root $r$ and prescribed parent map with $p(i)\ne i$ off the root, exactly one of these alternatives holds.

* Some invertible linear image of $v$ satisfies every weak step for this map.
* There are at most six off-root indices and nonnegative real coefficients $q_i$ such that

$$
\sum_i q_i (u\cdot x_i)(u\cdot d_i)\ge0\quad\text{for every }u,
\qquad \sum_i q_i x_i\cdot d_i>0.
$$

Here $x_i=v_i-G$, $d_i=v_i-v_{p(i)}$. The second condition asks for a nonzero positive semidefinite symmetric three-by-three matrix. Its determinant can vanish. This matters when all the obstructing matrices are singular. The weights need not be rational.

[MetricCone](MetricCone.lean) expresses positive definite metrics as an open convex set of six real coordinates. A square root recovers an invertible linear image. [Alternative](Alternative.lean) separates this open cone from the intersection of the closed step halfspaces, then uses real duality and sparsification. [SixReject](SixReject.lean) tests the separating form on the identity and on the identity plus a nonnegative rank-one perturbation to prove necessity. Conversely any positive definite metric dominates a positive scalar multiple of the identity. The remainder can be factored, and summing the directional inequalities on its rows proves strict positivity on the original metric.

[SixAudit](SixAudit.lean) proves V13.Orbit.sixCount and sixPaths. Thus nonexistence at a given count is equivalent to such an obstruction for **every** full-dimensional vertex configuration and every candidate map. For a fixed thirteen-vertex path the quantifier over maps drops out. The support bound is uniform. The actual subset and weights may depend on the configuration. The missing step is coverage of the continuous configuration space. No finite sample or external residual list is treated as coverage.

## Bounded coordinates for the six-step alternative

[Box.lean](Box.lean) reduces nonexistence at any count to the six-step test on lists in $[-1,1]^3$ with root at zero and all three coordinate unit vectors present. At thirteen vertices this leaves only nine other labels (27 scalar coordinates) for each discrete choice of the three axis labels. The hull always contains the fixed coordinate tetrahedron. Full dimension and the requirement of distinct extreme points are retained.

[Anchor](Anchor.lean) transports extreme points and the normalized volume integral by translation. After moving the root to zero, choose a triple of vertices maximizing the absolute determinant. [MaxTriple](MaxTriple.lean) proves this maximum is positive and uses the determinant formula for basis coordinates to put every vertex in the cube. This change of coordinates need not preserve Euclidean blocking. The test on the transformed list asks about **all** invertible linear images, so the inverse change keeps a witness available. Conversely, if a normalized full-dimensional list has no six-step obstruction for a prescribed map with no off-root self-loops, [SixReject](SixReject.lean) recovers an invertible image satisfying all steps. That image gives the required solid.

V13.Orbit.boxedPaths is the specialized equivalence for any of the seven paths. This gives a bounded domain, not a completed cover. The extreme-point condition may fail on the boundary of a family of lists, and no uniform conditioning bound on the metric is assumed.

## The entire lower-bound question on a closed cube

[Through.lean](Through.lean) proves for every $n$ that $n<V_U$ is equivalent to V13.Orbit.cleared $n$. For each rooted map on $n$ labels take **all** lists in the cube with the root at zero and each coordinate unit vector present. Require a six-step certificate of failure for each such list. There is no additional extremality, separation, conditioning, volume or face-lattice hypothesis on the lists. The unit coordinate tetrahedron already guarantees nonempty interior.

* A rooted map admits a natural number rank strictly decreasing towards the parent off the root. A genuine blocking tree satisfies this by strict radius growth on distinct vertices. When the input has fewer than $n$ vertices, duplicate labels to fill the list. Route every duplicate to the original parent, or to the original root when duplicating that root. This preserves the generating hull, the metric inequalities and the existence of a decreasing rank.
* If the six-term certificate fails for any list, [Arbitrary.lean](Arbitrary.lean) recovers an invertible linear image satisfying all weak steps. Every nonempty set of labels closed under steps contains the root by rank descent, even if some labels coincide. [Cuts.lean](Cuts.lean) then gives a single strict local maximum on the actual boundary. Removing redundant generators leaves a genuine witness with at most $n$ vertices and exactly the same mass distribution.

Consequently $V_U=14$ is equivalent to clearing the single size 13. Also $V_U=13$ is equivalent to clearing size 12 and failing to clear size 13. Failure at size 13 alone gives an upper bound of 13. It need not give exactly thirteen extreme points. These are reductions, with no claim that either cube has been cleared.

## A uniform gap against rank-one metrics

[RankGap](RankGap.lean) applies to every normalized list, including collisions, and every rooted parent map. For any nonzero vector $u$, some off-root step satisfies

$$
\|u\|^2\le 96(n-1)(u\cdot x_i)(u\cdot d_i).
$$

For thirteen labels and a unit vector this forces at least one violation of size $1/1152$ in the rank-one metric $uu^T$. The offending index may depend on the direction.

[PositiveRise](PositiveRise.lean) orients $u$ so the root projection is nonpositive. If all products are at most $\epsilon\ge0$, the squared positive part of the projection can grow by at most $2\epsilon$ along a step. A decreasing integer rank bounded by $n-1$ gives a maximum positive part $M$ with $M^2\le2(n-1)\epsilon$. The true centroid bound puts all projections in $[-3M,M]$. The four fixed vertices therefore give $|u_k|\le4M$ for each coordinate. This leaves rank two and genuine full-rank metrics to consider.

## A quantitative restriction on nearly rank-one factors

[Remainder.lean](Remainder.lean) applies to every rooted map on a normalized list. Let $u$ be any one row of a factor of a feasible metric, and $a_j$ its other rows. Then

$$
\|u\|^2\le162(n-1)\sum_j\|a_j\|^2.
$$

The proof allows any finite number of other rows and does not assume the factor is invertible. The diameter squared of the cube is 12. By the one-point centroid inequality every centered vertex has squared norm at most $27/4$. Completing a square gives $(a\cdot x_i)(a\cdot d_i)\ge-27\|a\|^2/16$. Combine this with the preceding rank-one gap.

For 13 labels the constant is 1944. In particular, on normalizing the sum of all squared row norms to one, at least $1/1945$ remains outside any single row. This controls approach to a line, without ruling out collapse to a plane.

## A five-step alternative at a planar limit

Keep the original full-dimensional uniform solid and its volume centroid. Suppose two rows $a,b$, with $a\ne0$, give a projected metric $aa^T+bb^T$ satisfying the weak steps of the prescribed map. Then all invertible images fail **if and only if** the six-step obstruction exists with at most **five** terms, all tight in that projection. This is an exclusion test, distinct from the five-term optimality identity for realizable maps.

[ActiveRows](ActiveRows.lean) shows that any nonnegative obstruction evaluates to zero on the given projected metric. Its value is a sum of nonpositive terms, so every positive multiplier is on a tight step. Sparsifying these rows gives linearly independent forms annihilating the same nonzero vector in a six-dimensional space. This leaves at most five. The converse follows directly from the six-step test.

[PlaneRows](PlaneRows.lean) proves the specialization without any nonsingularity requirement on the projected metric. In a normalized cube with a rooted map, failure of the restricted obstruction gives a genuine mono-unstable witness at or below the label count. The two rows project centered vectors from the same three-dimensional body. A centroid computed using uniform planar area would change the test.

## A continuous exclusion around a two-arm configuration

[Window](Window.lean) gives an application to a specified labelled family on 13 points. Use the integer rows $P_i$ of V13.Tube.sample in cyclic order and take **any nonzero** real linear map $X$ on three-space, including singular maps. Require the actual centered vectors to satisfy

$$
\|v_i-G-XP_i\|\le h\|X\|_F \qquad (0\le i\le12).
$$

From root 0 cut the cyclic order after $k$, giving the two outward arms $1,\ldots,k$ and $12,11,\ldots,k+1$. Empty arms are allowed. V13.Tube.allCuts rules out the prescribed weak steps with $h=29$ at $k=6$ and $h=290$ at every other cut. The sample root is $(100000,0,0)$. This is a closed neighborhood defined **after centering**, with independent vector errors and common linear map. It covers all thirteen cuts of this given labelling, including examples of each of the seven root positions. It does not exhaust all labelled placements of any one path.

The proof only uses five steps for each of the two unbalanced groups and six for the balanced cut. Thus it excludes other trees containing the indicated steps as well. For a tested child and parent, the reference child norm is at most 80000 and their difference has norm at most 111000. [Tube](Tube.lean) bounds the change in each product by $(111000h+2h(80000+h))\|X\|_F^2$. An integer positive-definiteness check after this deduction certifies the entire neighborhood. Data are rounded and rescaled from Peng's two-arm numerical exploration. Clarabel proposed the three sets of weights. The proofs use exact arithmetic only.

## Checking the reference solid inside this family

[Actual.lean](Actual.lean) verifies all thirteen extreme points and an 18-tetrahedron volume decomposition for the integer rows in Window, translated so that the root is zero. The actual centroid of the untranslated rows is

$$
\left(-\frac{343973744692078}{13053969672161688},0,0\right).
$$

[SampleFit.lean](SampleFit.lean) proves that after centering, every invertible linear image meets the preceding neighborhood condition even at $h=1$. Thus all thirteen cuts are excluded for every such image. This is a nonempty family of real full-dimensional solids. The claim concerns the specified parent maps at root 0 only. For a different ordering or root this check by itself says nothing.

## Dropping the prescribed path for three roots

[RadiusTest](RadiusTest.lean) and [Branches](Branches.lean) now allow a parent at **any other label**. Use the same centered sample and error model as above with $h=3$. The smaller radius allows the test to use every pair, including the longest displacements, and all the comparisons of vertex radius against root radius.

At an internal node, choose a non-root vertex and try every parent. A cycle is impossible because every step between distinct vertices strictly increases radius towards the parent. Otherwise a branch may close by a weighted sum of its step constraints and root comparisons. Triples $(i,j,w)$ represent step weights if $i\ne j$ and radius comparisons $\|x_i\|^2\le\|x_r\|^2$ if $i=j$. Each integer matrix uses twice the quadratic form, subtracting $2400040 I$ per unit weight to cover the errors before checking positive definiteness. All selections, cycle paths, sums and pivots are checked in Lean.

The first three checks, [root 3](Orbit3.lean), [root 2](Orbit2.lean) and [root 4](Orbit4.lean), exclude all parent maps for those roots throughout the specified neighborhood. The search used Clarabel only to propose branches and weights. It does not require an adjacency assumption or prescribed face lattice.

[Root 1](Orbit1.lean) and [root 5](Orbit5.lean) are checked by the same unrestricted method. The recorded output for these two files stops at the last successful axiom report before a later module hit the kernel memory limit. The proof for root zero is being split into smaller checks. No conclusion for that root follows from this batch.

[Root zero](Orbit0.lean) is now verified for every parent map using [the first six branches](Arm0Part0.lean) and [the other nontrivial branches](Arm0Part1.lean). The self-loop is checked directly. The verification excerpt stops after the completed root-zero check. A separate symmetry module was subsequently revised to remove a linter warning.

## All roots and all parent maps in a continuous neighborhood

[FullOrbit](FullOrbit.lean) proves that **no solid** satisfying the centered error test with $h=3$ and a nonzero $X$ can be mono-unstable, for the thirteen labels of the sample. This time the root, the tree, the blocked pairs and the combinatorial type are unrestricted. In particular the actual thirteen-vertex integer solid above fails under every invertible linear image, now without restricting the root or the cyclic order of the blocking tree.

The last root representative, [root 6](Orbit6.lean), uses the five Arm6Part modules. [Symmetry](Symmetry.lean) transports the seven checked roots to all labels, reversing the order and changing the signs of the second and third columns of $X$. This works even for nonsymmetric perturbations. Across the seven explicit searches there are 535 internal nodes, 1,322 cyclic branches and 5,105 matrix checks. These counts describe the stored data. The proof checks each branch recursively and does not assume a node count. The first large root-zero run exhausted the kernel memory budget. Splitting at the first decision sufficed for that root. Larger branches for root 6 are also divided into separate proofs.

[CloudBounds](CloudBounds.lean) additionally allows different choices of points within a label's error ball in separate pair tests, provided there is a rooted parent map on the labels and the radius comparisons to the root remain possible. This is preparatory for allowing several vertices in each ball. The present neighborhood covers one reference family and does not decide the minimum.

## Arbitrarily many vertices near the thirteen reference points

[ManyPoints](ManyPoints.lean) removes the restriction of one vertex per reference label. Assign every actual vertex to one of the 13 labels with every label used. The same nonzero linear map $X$ is used throughout. For every assigned vertex the centered error must be at most $3\|X\|_F$ from its assigned reference image. Then there cannot be exactly one strict maximum at the uniform volume centroid.

[Clusters](Clusters.lean) chooses a farthest vertex in each group, breaking ties arbitrarily. Outside the group of the root its blocker has strictly greater radius and therefore lies in a different group. The group maxima increase strictly along the resulting parent edges. The chosen parent need not be the farthest vertex in its own group. This is why the implementation allows separate witnesses for different pairs. [OrbitConfirm](OrbitConfirm.lean) exposes the Boolean branch checks needed to reuse the same data in this stronger theorem.

## Allowing overlapping neighborhoods without a labelling

[Unmatched](Unmatched.lean) proves a version with no prescribed assignment. Let $X$ be any nonzero linear map, $G$ the actual volume centroid, and $B_i$ the closed ball of radius $3\|X\|_F$ about $G+XP_i$, using the same 13 integer rows. Assume every actual vertex belongs to at least one $B_i$, and every $B_i$ meets the solid. The intersection in this second condition can be at a non-vertex, and the balls may overlap. Then the solid cannot have a unique unstable point. There is no restriction on its number of vertices.

[Unlabelled](Unlabelled.lean) assigns each vertex to a covering ball and adds one point of the solid per ball. Every added point that is not the unique maximum admits a genuine blocking vertex. This follows by inserting it in the finite generating list and applying the strict boundary criterion to the unchanged hull. Choose a farthest point among each ball's finite assigned set. The representative in a non-root group either leads to a strictly larger group maximum or equals the true root itself. The latter group can point directly to the chosen root group by equality. A tie-breaking rank gives a rooted map in both cases. The previously certified pair tests then yield a contradiction.

## An exact four-variable LP at a planar solution

[PlanarLift.lean](PlanarLift.lean) removes the remaining positive-semidefinite test on the planar boundary. Fix a full-dimensional solid, its original uniform centroid and a parent map with no self-loops off the root. Suppose $a,b,c$ span three-space and the two rows $a,b$ satisfy every projected step. Put $L_i(u)=(u\cdot x_i)(u\cdot d_i)$ and $M_i(u,z)=L_i(u+z)-L_i(u)-L_i(z)$.

Then an invertible linear image satisfying all steps exists **if and only if** there are four real numbers $A,B,C,D$ satisfying

$$
 A L_i(a)+ B M_i(a,b)+ C M_i(a,c)+ D M_i(b,c)+L_i(c)\le0
$$

for every off-root index with $L_i(a)+L_i(b)=0$. There are no inequalities from strictly allowed steps. The planar input has to be feasible first. This result concerns existence of a suitable metric and does not prescribe arbitrary lifts of the original two rows.

For necessity and sufficiency, use the projected five-term alternative. A nonnegative quadratic obstruction vanishing on the planar metric vanishes at both $a$ and $b$. Polarization forces both to be null directions. In the given basis the only possible remaining term is a strictly positive multiple of the square of the third coordinate. Thus the obstruction is equivalent to nonnegative weights on at most five tight steps annihilating the four variable columns and giving a positive sum on the constant column. This is precisely infeasibility by homogeneous real duality after including a scale coordinate. V13.Orbit.fromHeightLP also works on the normalized cube allowing redundant labels.

## A two-center integral test for continuous support regions

[ShellIntegral](ShellIntegral.lean) checks polynomial certificates on an arbitrary compact convex body with nonempty interior in three dimensions. Use two continuous affine coordinates $x,y$ whose volume means vanish and whose absolute values on the body are bounded by one. The data specify halfplanes containing all coordinate values, and two points of the solid with given coordinate pairs. No condition on the third coordinate of either point is used.

For either marked point $P$, $t=9999/10000$, and any nonnegative continuous function $f$ on the body, the integral of

$$
f(Z)-t^3 f((1-t)P+tZ)
$$

is nonnegative. Indeed the second integral is that of $f$ over a homothetic subset of the body. Sum two such expressions. The functions in [ShellData](ShellData.lean) are squares or squares times two nonnegative affine factors. If the constant coefficient of the sum plus the absolute sum of coefficients of degree at least two is strictly negative, integration gives a contradiction because the two linear terms have zero mean.

[GridSix](GridSix.lean) verifies bivariate polynomial identities by exact integer evaluations on a seven-by-seven grid **and a degree proof**. Polynomial uniqueness is applied twice to extend the identity to every real pair. The grid is only for identity verification. The bounds apply everywhere, including the edges of the support region. These tests use the actual three-dimensional volume law.

### Two explicit forbidden points

Suppose the same centered coordinates take the pair $(1,0)$ somewhere on the body and satisfy the fourteen integer halfplanes in [Planes](Planes.lean), interpreted as $l_0+l_1 x+l_2 y\ge0$. Under the preceding hypotheses neither of the following pairs occurs.

| Pair | Certificate | Number of nonnegative summands |
| --- | --- | --- |
| $(0.520,0.440)$ | [ShellC0](ShellC0.lean) | 16 |
| $(0.712,0.309)$ | [ShellC1](ShellC1.lean) | 20 |

The two integer certificates were proposed using degree-six moment relaxations, Clarabel and rounding. The proof depends only on the checked integers. The application to a putative four-step cover still requires a proof of the outer halfplanes and the presence of at least one of the forbidden pairs.

## No four-step cover at any vertex count

[NoFour](NoFour.lean) proves V13.Shell.escapeFour. Let $K$ be the full-dimensional convex hull of any finite list in three-space, with uniform centroid $G$. From any listed point $R\ne G$, some listed point cannot be reached within four weak steps. A step from $A$ to $B$ requires

$$
(A-G)\cdot(B-G)\ge\|B-G\|^2.
$$

Even intermediate points anywhere in $K$ are allowed. Shorter walks can be padded by repeating a point. In particular every blocking tree for a mono-unstable solid has height at least five, with no upper bound on its number of vertices.

Here is the application of the two certificates. Center at $G$ and measure lengths in units of the root radius. Select a generator at axial coordinate at most $-1/3$ by the centroid support bound. If all generators were reachable in four steps, write the first intermediate point on that walk as $(b,w,0)$ with $w\ge0$. The first step implies $b^2+w^2\le b$. Four rational three-step bounds on the tail in [TailBounds](TailBounds.lean) imply $0.46\le b\le0.84$. [FirstBend](FirstBend.lean) checks that for $b\le0.56$ the triangle with vertices $(0,0),(1,0),(b,w)$ contains $(0.520,0.440)$. For $b\ge0.56$ it contains $(0.712,0.309)$. Both cases force $w>0$.

[ChartFrame](ChartFrame.lean) and [FirstMark](FirstMark.lean) choose the transverse coordinate, prove the integral normalization and realize the forced point by convexity. [SupportRegion](SupportRegion.lean) and [FixedFaces](FixedFaces.lean) deduce all fourteen halfplanes from the four-step hypothesis using rational quadratic estimates. Convexity extends each estimate to the solid. Either forced point now contradicts one of the two integral certificates.

For the earlier height result and its different section-area argument see [Peng's height-four notes](../../thirteen-vertices/HEIGHT4.md). See also the geometric exclusions in [0thomas's PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492). The Lean proof above does not use the earlier interval tables. There is no numerical interval change here.

## A strict directional gap for arbitrary convex bodies

[Separate](Separate.lean) extends the four-step obstruction beyond finite hulls. For **every compact convex body with nonempty interior in three-space** and every $R\in K$ distinct from the uniform centroid $G$, the closed convex hull of endpoints of four weak steps from $R$ does not cover $K$. Intermediate points can be anywhere in the body. Equivalently there exist $z\in K$, a direction $u$ and $d>0$ such that
$$
u\cdot(y-G)+d\le u\cdot(z-G)
$$
for every such endpoint $y$. No common numerical value of $d$ is asserted.

[CompactWalk](CompactWalk.lean) proves compactness of the endpoint sets by adjoining the last step as a closed condition and projecting a compact product. If the closed convex hull covered the body, its minimum projection would give an actual endpoint at axial coordinate at most $-1/3$. Closed halfspaces and the root ball propagate from endpoints to that hull. The two integral certificates then contradict the necessary first intermediate point. Strict separation gives the displayed gap.

## Ten vertices reduced to 124 explicit parent maps

[CompactTen](CompactTen.lean) gives two equivalent formulations.

* V13.BranchTen.tenLists says a ten-vertex witness exists exactly when one of the 124 maps in [TenLabels](TenLabels.lean) admits a full-dimensional list of distinct extreme points satisfying its off-root dot-product inequalities at the true volume centroid. No mono-instability hypothesis is included in that finite list of tests.
* V13.BranchTen.compact124 says $11\le V_U$ exactly when the six-step obstruction holds on the entire normalized cube for those same maps. A single failed obstruction there recovers a witness with at most ten vertices. The lower bound of ten then forces the count to be ten.

[Family](Family.lean) generalizes the attachment and transport proofs, now using the unrestricted height theorem. The Attach modules check 4,020 rooted relabellings. At size ten the TenTips files dispatch 402 entries by the four-step obstruction, 146 by the three-mark test and 47 by the two-level condition. Of the 719 terminal entries, 124 remain. These numbers describe the indexing. The exhaustiveness proof generates every possible attachment in Lean and does not take the numbers or isomorphism enumeration on trust.

See [Peng's calculation for the lower bound eleven](https://hexagonmath.org/2612.01593v1) for earlier arithmetic certificates. This reduction requires no earlier ten-label arithmetic data. It leaves the 124 actual tests to be discharged.

## The first of the ten-label matrix tests

[Single47](Single47.lean) excludes terminal entry 47. The first-moment direction has coefficients $(69,1,1,1,25,23,16,5,4,4)$. On each of 84 possible four-sets through the root, adding the indicated nonnegative combination of the nine step inequalities gives a positive definite form. Positive weighted projections on all cells contradict the zero mean from the root decomposition.

[TenTable](TenTable.lean) and [TriplesTen](TriplesTen.lean) verify the lists of possible triples. [Triangle](Triangle.lean) proves symmetry structurally and uses only the successive integer pivot tests for each local form. The checks are divided into smaller pieces to fit the kernel memory budget. The data come from [Peng's earlier ten-label verification](https://gist.github.com/Magicalliuning/5319290ca5ab2d2de2b30580a2b203d3/f2432797b02e1d0e3fb1e07553dc95bbf14e9e68), trees.b85 SHA-256 d0c7b4cfe48a76574d4e011db1b78c33a587ff530de082f5c49694f7d7fa96bd. The author's numerical margin claim is not needed. Here all step inequalities are used at zero tolerance.

[After1](After1.lean) removes this test from the equivalence. Exactly 123 tests are listed on the right at this stage. The first attempts at checking a whole batch and simplifying the combined Boolean failed on memory and elaboration limits. [BatchGlue](BatchGlue.lean) joins the small checks explicitly.

## Five checked single-apex entries and a general multi-apex rule

[After5](After5.lean) reduces the list to 119. The additional entries 84, 102, 109 and 141 each use 84 four-set checks. With entry 47 this gives 420 checks. The input coefficients are from the same earlier public table.

[ManyCertified](ManyCertified.lean) proves a general matrix rule for any number of apices and any number of volume comparisons on the first fan. The local matrix at that apex includes a correction only at the matching four-set. Each comparison has two separate inequalities for every corner. The additional constants for all comparisons enter the final sum. Applying the rule to a concrete tree still requires its matrix and corner checks.

[After10](After10.lean) removes entries 142, 177, 197, 205 and 215. This gives 840 checked single-apex forms across ten entries, and an equivalent list of 114 remaining realization tests.

## All 35 single-apex entries checked

[After20](After20.lean) and [After35](After35.lean) remove the remaining single-apex tests. All 35 entries use exactly 84 candidate four-sets each, totaling 2,940 local forms. V13.BranchTen.lower35 is the equivalence of the lower bound eleven with nonrealization of the explicit remaining 89 maps. Sixty of those have ordinary two-apex data in the earlier calculation. The others use extra comparisons, three apices or split moments. These counts do not certify any of the remaining entries.

## First 20 ordinary two-apex cases

[PairAfter10](PairAfter10.lean) and [PairAfter20](PairAfter20.lean) prove the reductions to 79 and then 69 parent maps. Each of the twenty checks uses one global positive sum and two fans with 84 four-sets each. This adds 3,380 positive forms. The two apices need not have the same decomposition. Only their radial second moment is identified after averaging by the actual volume fractions. The coefficients are drawn from the same earlier ten-label table.

[PairAfter30](PairAfter30.lean) adds the next ten ordinary two-apex certificates. The 30 now verified use 5,070 positive forms. Combined with the single-apex tests this leaves an equivalent list of 59 ten-label maps.

[PairAfter40](PairAfter40.lean) reduces the ten-label problem to 49 maps. This includes the checks for entries 640, 641, 657, 658, 659, 674, 675, 681, 682 and 683 using 1,690 additional forms.

## The ordinary two-apex cases are complete

[PairAfter50](PairAfter50.lean) and [PairAfter60](PairAfter60.lean) reduce the problem to 39 and then 29 ten-label maps. The 60 ordinary two-apex entries use 10,140 positive forms. Together with the 2,940 single-apex forms there are now 13,080 exact local and global checks for 95 of the original 124 maps. The remaining list consists of four cases with volume corrections, one additional three-apex case and 24 cases from the split-moment calculation. No assumption that these 29 are realizable or have been excluded is made.

## Split matrix checks for projected steps

[RadialSplit](RadialSplit.lean) projects the centered coordinates onto the root axis and its orthogonal complement. Each directional interval is imposed only on the axial coordinates. [SplitProof](SplitProof.lean) checks a positive definite axial matrix and the transverse principal block after removing the vanishing root coordinate. The two matrices share the same nonnegative spatial step multipliers. This gives positivity of the sum even if neither set of projected steps alone is feasible. The inequalities include the endpoints of each coordinate interval.

[SplitMean](SplitMean.lean) then eliminates the two sets of common moments separately over the apices, retaining the true spatial volume fractions. The local expression uses twice the matrix convention of [Peng's earlier split certificate](https://hexagonmath.org/2612.01593v1), so the corresponding step and interval multipliers must also be doubled. These lemmas establish a checking rule. They do not check the particular boxes or the interval cover.

## Only the 24 split-moment tests remain at size ten

[Last24](Last24.lean) removes the last five ordinary cases. Entries 112, 113 and 349 each use two apices with three volume comparisons. Entry 347 uses three apices and six comparisons. Entry 706 uses three apices without comparisons. These five files add $3(169+24)+(253+48)+253=1133$ positive forms. In total 14,213 forms have been checked for 100 of the 124 maps.

V13.BranchTen.final24 expresses ten-vertex existence as a disjunction over the 24 remaining full-dimensional realization tests. V13.BranchTen.lower24 gives the corresponding lower-bound equivalence. These are the maps with the closed projection boxes in the earlier split-moment certificate. The checks above do not use those boxes. This remains a reduction to 24 maps, with no change to the unconditional formal interval.

## Reproduction and attribution

Use Lean 4.33.1 with Mathlib revision recorded in [lakefile.toml](lakefile.toml). From this directory with elan installed, run

~~~sh
lake update
lake exe cache get
lake env bash check.sh
~~~

The author-side check used the pinned prebuilt Mathlib dependency and compiled all 736 local modules in stages, using empty output directories and checking the source hashes against the clean dependency build. [Audit.lean](Audit.lean) checks the specialization at 13 and prints definitions, types and transitive axioms. [Build output](verification.txt) records only propext, Classical.choice and Quot.sound for the audited results. The first attempt at assembling the eight-vertex branches failed to discharge the invalid index pairs. The final pass uses the explicit finite proof in OrderedPairs. The recorded prefix stops before the failed aggregation and the second pass includes the corrected assembly. No independent review is claimed.

This AI-assisted research and formalization used OpenAI Codex. [Boundary.lean](Boundary.lean) adapts contact lemmas from Peng's [earlier pyramid work](https://hexagonmath.org/abs/2612.02302). See also [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) on the blocking method, [the earlier tree filter](../../thirteen-vertices) and 0thomas's proposed bounds [351492](https://github.com/lefttosolve2/open-math-agents/pull/351492) and [375363](https://github.com/lefttosolve2/open-math-agents/pull/375363). None of those tree exclusions is an input to the Lean result. No priority claim is made.
