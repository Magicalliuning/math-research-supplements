# Growing an ordered hull of separated vertices

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This is a necessary condition in the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). It holds at arbitrary vertex counts, including thirteen. It leaves the exact minimum open.

The [eight-point result](#eight-separated-vertices) gives a quantitative separation bound and a simultaneous ordered growth property.

## Ordered approximation

Let $R$ be the distance from the unique unstable vertex to the uniform volume centroid. Center all positions at that centroid. [V13.Separation.five](ShortSlack.lean) selects five actual vertices starting with the unstable vertex. Each new vertex is separated from the entire preceding hull by a linear functional with gap greater than $R/55$ after normalizing the functional. In particular all ten pairwise distances exceed $R/55$.

[GreedyHull](GreedyHull.lean) proves a more general rule for any rooted family of weak steps. For a chosen distance $D\ge0$, begin at the root. A vertex is covered if every linear functional $u$ evaluates there at most $D\|u\|$ above the maximum on the selected list. When an uncovered vertex exists, select one of smallest rank in the descent to the root. Its blocker is already covered. In the child's own direction, some earlier selected label therefore gives an approximate parent.

[SupportSample](SupportSample.lean) takes $D=\delta R$. If the process stops early, pad by copies of the root. For the resulting ordered sample $Y$ one has simultaneously

* $\|Y_i\|\le R=\|Y_0\|$ and $R>0$,
* each non-root label $i$ has an earlier $j$ with $\|Y_i\|^2-Y_i\cdot Y_j\le\delta R^2$,
* for every $u$ and every $i$ some $j$ satisfies $u\cdot(Y_i+3Y_j)\le3\delta R\|u\|$.

The last condition uses the true three-dimensional volume centroid through [the one-point support inequality](../Support.lean). It does not replace it by the centroid of the sampled labels. Ruling out all such samples of size $m$ ensures $m+1$ separated true vertices.

## Reach and reduction at seven labels

For any three approximate steps with common error $\epsilon$ from $A$ to $B$, [directThree](ShortSlack.lean) proves $-A\cdot B\le\|A\|^2/4+7\epsilon/2$ by two squared norms. This excludes a four-label sample at every $\delta<1/54$.

[SlackReach](SlackReach.lean) tracks the additive cost in the earlier quadratic reach argument. [TwoStarts](TwoStarts.lean) shows that at $0\le\delta\le1/215$ some label is beyond three approximate steps from both the root and any specified first child. The direction is the root vector plus $513/1000$ of the child's vector. The rational parameters were proposed by numerical optimization. The proof checks the inequalities on the continuous domain.

[SevenOrder](SevenOrder.lean) then shows that every seven-label sample at that tolerance can be relabeled as a chain of five steps plus one leaf attached to any of its six nodes. [SlackGram](SlackGram.lean) provides an integer pivot rule for combinations of approximate steps and support tests. No classification of the original thirteen-label trees is assumed.

## Eight separated vertices

[EightSpread](EightSpread.lean) proves that every full-dimensional homogeneous mono-unstable convex polyhedron in three-space has **eight actual vertices**, starting with the unique unstable vertex, with all pairwise distances greater than $R/1000$. The same ordered selection simultaneously has the support gap and approximate parent property above at $\delta=1/1000$. [SixSpread](SixSpread.lean) gives six vertices at the larger threshold $R/215$. The five-, six- and eight-point statements need not use nested selections.

[ChainShape](ChainShape.lean) translates the seven-label reduction into six possible attachments. For each, use $u=Y_0+Y_1$ and the support inequality at label zero. On the surviving branches use a second direction specific to the attachment and the first outcome. All seven outcomes of each query are included. The proof files for attachments [0](Spread0.lean), [1](Spread1.lean), [2](Spread2.lean), [3](Spread3.lean), [4](Spread4.lean) and [5](Spread5.lean) use 13, 13, 13, 13, 19 and 19 positive definite integer forms respectively. These 90 tests are checked by the Lean kernel. Clarabel was used to propose directions and nonnegative coefficients. Its output is not trusted.

In each check the assumed comparisons would make the weighted form nonpositive. Indeed for a direction $u=\sum a_iY_i$ one has $\|u\|\le R\sum |a_i|$, so the allowance in the support comparison is at most $3\delta R^2\sum |a_i|$. A step has allowance $\delta R^2$. Subtract these multiples of the squared root radius before combining. Strictly positive pivots contradict nonpositivity because $Y_0\ne0$.

[TrueCorners](TrueCorners.lean) handles weak projections with duplicate and non-extreme labels. Every strict exposing radial functional traps its fiber. Rank descent forces such a fiber to contain the root. Keeping only true corners preserves the support condition and produces a weak tree on those corners. The argument for this step requires no ambient interior of the projected hull.

## Returning to the uncentered labels

[CornerSpread](CornerSpread.lean) proves the preceding-hull separation explicitly for every point of the preceding convex hull. [Observation](Observation.lean) applies this to a linear observation $L$ of a normalized three-dimensional list, centered by the **original** spatial centroid. Suppose $L\ne0$ and the observed vectors pass the weak inequalities of a rooted map. There is an ordered choice of eight original labels beginning with the root, all projecting to true corners of the image. For each new label $i$, let $z$ be any point in the convex hull of the previously chosen **original** positions. For the original hull $K$ and its uncentered coordinates one has

$$
2000(v_i-z)\notin K-K,\qquad
\|v_i-z\|_1>1/2000.
$$

The first assertion follows by applying $L$ to a hypothetical difference of points in $K$, whose image has norm at most twice the observed root radius. For the second assertion use that the origin and all three unit axes occur in the original list. The image of each coordinate unit vector has norm at most twice the same radius.

[ProjectionCount](ProjectionCount.lean) gives a necessary restriction in the count problem, valid for every rooted map. For all seven paths it can be imposed on the uncentered coordinates before a metric is selected. A feasible planar projection of a thirteen-label list must have at least eight distinct extreme points, so at most five labels can remain after choosing one representative per projected corner. This holds even if the projection fails the full-rank lift test. [SpacingFilter](SpacingFilter.lean) preserves a pairwise version with a $6\delta$ error allowance when every coordinate is perturbed by at most $\delta$.

## Short walks from a few centers

[FanCover](FanCover.lean) and [MarkedReach](MarkedReach.lean) prove a directed covering rule. On $n$ labels one can mark the root and at most $\lfloor(n-1)/(k+1)\rfloor$ additional centers. Every label has one of these centers among itself and its first $k$ ancestors. The construction takes disjoint sets of $k+1$ consecutive labels avoiding the root, marking the top of each. Choose a set with highest top rank at each stage. Every intersecting set still eligible at that stage contains that top. The formula therefore counts disjoint sets even though the resulting reachable regions may overlap.

[SupportCover](SupportCover.lean) transfers the reach inequalities to the whole hull by selecting a support-maximizing label. For up to thirteen labels the root and at most two additional centers suffice at four steps. Each additional center can be reached from the root within eight steps. For up to eight labels the analogous numbers are one additional center, three steps per region and four steps to the additional center. This is a necessary geometric restriction. It imposes no hypothesis about previously excluded trees.

[LongAxis](LongAxis.lean) checks fixed centers for all seven root placements on a thirteen-label path up to reversal and each tested twelve-label path with a single extra leaf. The spine is numbered starting at zero, and the spare leaf is label 12. The extra leaf joins one of spine positions 1 through 5, allowing reflection. There are no requirements on coordinate symmetry.

| Walk budget | Thirteen-label path, in addition to the root | Twelve-label spine and one leaf, in addition to the root |
| --- | --- | --- |
| 3 | 3, 6, 9 | 3, 6, 8 |
| 4 | 4, 8 | 4, 7 |
| 6 | 6 | 6 |

[ListedTrees](ListedTrees.lean) verifies the eleven supplied parent strings by explicit root-preserving bijections and all parent equalities. These correspond to the tree data recorded for [desk note 3182063](https://lefttosolve.com/api/desk/board?problem=fewest-vertices-homogeneous-mono-unstable-polyhedron&since=3182062). For related work see [0thomas’s interval PR](https://github.com/lefttosolve2/open-math-agents/pull/375363). The public API can roll older notes out of its response. The data and the permutations are explicit in the module. The check does not verify any external continuous exclusions, and these eleven strings together with the seven paths are not assumed to be an exhaustive list.

[NamedReach](NamedReach.lean) proves the common support statement at all three scales. For any direction and any point of the hull, one supporting label can be used simultaneously at all three walk budgets. At each budget a center from the indicated row reaches that same label and gives all quadratic reach bounds in that direction. The result includes the eleven explicit permutations.

## Four-step obstruction in projected space

[ObservedEscape](ObservedEscape.lean) extends the [earlier four-step obstruction](../NoFour.lean) to a finite hull obtained by a linear observation of the centered solid, even a singular one. Assume the observed support inequality and a nonzero root. Some generating label cannot be reached from the root by four weak steps, even when every intermediate position in the observed hull is allowed. The proof pulls the two chart coordinates back to the original solid. Both coordinate integrals still vanish in the original volume measure. No planar area centroid is substituted.

[TreeHeight](TreeHeight.lean) constructs exact integer depths and bounds the number of steps before hitting a selected set of labels containing the root by the size of its complement. This keeps track of the remaining budget outside a chosen branch.

## Joint constraint on one intermediate point

[WalkLens](WalkLens.lean) turns each quadratic reach estimate into a ball constraint. Suppose the same unknown point $C$ lies between endpoints $A,B$ of a walk and satisfies

$$
\|C-bA\|^2\le s\|A\|^2,\qquad \|B-aC\|^2\le t\|C\|^2.
$$

For $l\ge0$, put $D=1+l(a^2-t)$ and $W=bA+laB$. Whenever $D>0$ the proof gives

$$
\|DC-W\|^2\le\|W\|^2-D\big((b^2-s)\|A\|^2+l\|B\|^2\big).
$$

A further walk leaving $C$ can be bounded with the same ball. These inequalities retain the dependency on both endpoints even when the positions occupy three dimensions. For related bounds on earlier points see the support lemmas of [0thomas's proposed exclusion](https://github.com/lefttosolve2/open-math-agents/pull/375363).

## One chain and an explicit allowance for side branches

[Spine](Spine.lean) keeps a longest root-to-label chain in a rooted family on $n$ labels. If its length is $h$, every label is reached from one of its positions in at most $n-1-h$ extra steps. If attachment occurs at depth $t$, the number of extra steps is also at most $h-t$. The first bound counts labels before the first ancestor on the chain. The second uses maximality of its depth.

In a passing observation with the volume support property and a nonzero root, the four-step obstruction gives $h\ge5$. Mark the position three steps before the end, at depth $d=h-3$. [BranchWindow](BranchWindow.lean) proves a common restriction. Every label is reached either from this mark in at most three steps, or from an earlier chain position in at most $n-4-d$ steps. The marked position and all earlier ones come from the same walk, so the preceding forward and backward inequalities apply jointly. [WalkStep](WalkStep.lean) supplies a recurrence for rational enclosing balls.

* For thirteen labels $2\le d\le9$, with side allowance $9-d$.
* For eight labels only $d=2,3,4$ remain, with side allowances $2,1,0$ respectively.

This is a continuous restriction and does not exclude the three windows at eight labels. No sampled moment calculation forms part of the proof.

## The terminal mark cannot be axial

For a passing observation with at most eight true corners choose the marked position $B$ as in the three cases above. Let $R$ be its root vector, $r=\|R\|$, and subtract the projection of $B$ on the root line to obtain $B_\perp$. [TransverseMark](TransverseMark.lean) and [EightWindow](EightWindow.lean) give the joint bounds

$$
\|B\|\ge r/3,\qquad \|B_\perp\|\ge r/36,\qquad R\cdot B\ge0\ \Longrightarrow\ \|B_\perp\|\ge r/6.
$$

A point with axial dot product at most $-r^2/3$ cannot be reached in three steps directly from the root. Therefore the marked branch must reach such a point. The predecessor of the mark lies within three steps of the root. Combining these comparisons forces a nonzero transverse coordinate even for highly singular observations. This removes the collinear mark from the remaining continuous parameter regions.

## A support obstruction to diameter at most six

[RadiusEscape](RadiusEscape.lean) proves `V13.Diameter.originalSeven`. **Every weak blocking tree on an actual homogeneous mono-unstable solid has undirected diameter at least seven**, at every vertex count. The statement is explicit about what is measured. There are two labels such that the numbers of parent steps to a common ancestor always sum to at least seven. The proof first works for arbitrary finite centered families in Euclidean three-space having the one-third support property and a nonzero root. It allows coincident positions and does not need full dimension at this step.

Here is the short contradiction. Pick a deepest label and write $R,A,B,C$ for its ancestors six, five, four and three steps back, staying at the root when necessary. If all pairs meet within six steps in total, $R$ is the root. Every label is either $R$, within one outward step of $A$, within two of $B$, or within three of $C$. All steps are weak. Let $Z$ be a point from this union of four regions.

For any direction $u$ and any reference $P$ in the family, some $Z$ must satisfy $u\cdot(P+3Z)\le0$. [DiameterProof](DiameterProof.lean) disproves this requirement with just three choices of direction, the last two used in mutually exclusive cases.

1. Take $P=R$, $u=R+A$. The first three regions are impossible. Write the remaining path as $C,U,V,W$.
2. If $9\|B\|^2\le4\|A\|^2$, take $P=A$, $u=33A+100B$. All four regions are impossible.
3. Otherwise take $P=B$, $u=2R+2A+50B+36C-5V-3W$. Again all four are impossible.

[DiameterCore](DiameterCore.lean) encodes the four endpoint classes and [DiameterTest](DiameterTest.lean) supplies the branch implications. Unused auxiliary vectors are set to zero. The 3 + 4 + 4 positive-definiteness tests were proposed using Clarabel and are checked by exact integer pivots in the kernel. The bound is a structural restriction. It does not use a count of remaining thirteen-label trees.

For related one-third support obstructions see [Dr.Jo's preprint](https://hexagonmath.org/2612.02973v1), the earlier [one-point formalization](../ProjectionOnly.lean), and the geometric diameter arguments in [0thomas's work](https://github.com/lefttosolve2/open-math-agents/pull/375363). The present theorem concerns the weak support relaxation and gives an independent Lean proof. It makes no claim to a best diameter bound for actual solids.

[PathTight](PathTight.lean) specializes the result at eight labels. The ancestor chains from the two distant labels have seven edges in total, intersect only at the root and exhaust the labels. Thus an eight-corner passing projection has a weak tree which is a path, irrespective of the total number of vertices in the original spatial lift. The root need not be an endpoint. The theorem `V13.Diameter.mandatory` restricts the exact test at every count, including thirteen, to rooted maps satisfying the distance bound.

## Scope and replay

For the earlier result with eleven points and a much smaller separation threshold measured in the difference body, see [Peng, Eleven separated vertices](https://hexagonmath.org/2612.01593v1). The present proofs use the support inequality directly. They do not require a ten-label exclusion. The [earlier reach argument](../Reach.lean) and [integer pivot method](../Pivot.lean) are reused or adapted. See [the parent formalization](../README.md) and [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) for the setting. No priority claim is made.

Use the pinned Mathlib cache and run `lake env bash separation/replay.sh` from the parent directory. The [source manifest](sources.sha256) lists the transitive closure. The [checks](verification.txt) are successful module excerpts from author builds in empty output directories with source-hash checks on prebuilt dependencies. No independent review or platform acceptance is claimed.
