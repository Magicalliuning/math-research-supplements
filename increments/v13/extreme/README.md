# Extremal metrics for prescribed blocking trees

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This is a reduction for the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). The exact minimum remains open here.

For the exact count criteria see [the compact parameter space](#a-single-compact-parameter-space-without-a-prescribed-tree), [the Boolean test](#the-original-question-as-an-integer-test), [the two branches](#exact-statement) and [the lattice version](#integer-weights-and-a-raw-lattice). The [previous thirteen-vertex projection example](../CloudView.lean) and the [separate five-vertex example](../shadow-probe/README.md) test different types of lost projection information.

## The positive definite branch

Fix a finite list of points in three-space, a root and a parent map. Center at the uniform **volume** centroid of their convex hull. With centered child vector $x_i$ and child-minus-parent difference $d_i$, retain the non-strict inequalities $x_i^T M d_i\le 0$ at all non-root labels. Equality is allowed because the question uses strict boundary maxima.

[ExtremeMetric](ExtremeMetric.lean) intersects the tests with positive semidefinite symmetric metrics of trace one. A positive definite solution gives a point in this compact slice. Maximize the sum of squares of the six independent entries. At a maximizer no nonzero traceless direction preserving every tight test can stay inside the positive semidefinite cone for both signs of small displacement. Strict inequalities persist by finiteness. This is the midpoint identity for the sum of squares.

[SelectRows](SelectRows.lean) proves that whenever this maximizer is positive definite, **five distinct tight non-root labels** together with trace one determine the metric uniquely among all symmetric matrices. The selected equations need only be solved linearly. Check definiteness and all remaining inequalities separately. The five rows need not be the only active rows. A singular maximizer requires separate analysis.

This formalizes the metric perturbation argument in [Peng's earlier contact note](https://gist.github.com/Magicalliuning/1bfffbfe55e4cc4ce089e20745abe5d4/c76f0fac665fd1941ce9b42207b2dfb040054823) for a fixed parent map. A tight requested step need not be a radial contact with every other exit non-strict. No minimality, excluded-tree list, or genericity of positions is assumed in the five-row result. See [the underlying formal model](../README.md) and [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) for context.

## The rank-two branch and its converse

[TwoAxes](TwoAxes.lean) uses a spectral decomposition and [the rank-one gap](../RankGap.lean) to show that a singular slice point on a rooted normalized list is $aa^T+bb^T$ with $a,b$ nonzero and orthogonal. Choose a third vector $c$ completing a basis. Neither changing the metric nor projecting the rows changes the solid used for the volume integral.

Write $L_i(a)=(a\cdot x_i)(a\cdot d_i)$ and $B_i(a,b)=L_i(a+b)-L_i(a)-L_i(b)$. The projected tests are $L_i(a)+L_i(b)\le0$. At a singular maximizer [FlatPivot](FlatPivot.lean) finds **two distinct tight non-root labels** whose two rows $(L_i(a),B_i(a,b))$ have trivial common kernel. Indeed the perturbations $u aa^T+v(ab^T+ba^T)$, corrected by a multiple of the original metric to preserve trace, remain positive semidefinite for both signs of a small parameter. At a tight step the trace correction contributes zero. The rigidity argument therefore gives the claimed two equations. These fix the metric up to scale in its plane. The plane itself remains variable.

Retain the [four-variable lift test](../PlanarLift.lean). For every projected equality, impose

$$
A L_i(a)+B B_i(a,b)+C B_i(a,c)+D B_i(b,c)+L_i(c)\le0.
$$

This single joint system must be feasible. With only the two independent equalities, the first two columns already solve arbitrary right-hand sides, so $C=D=0$ works. [PairException](PairException.lean) proves that lift failure in the presence of a separating pair needs at least a third tight label.

## Exact statement

[TwoBranches](TwoBranches.lean) proves the following equivalence for each rooted map on any list in the [normalized cube](../Box.lean), including repeated and redundant labels. There is a positive definite metric passing all its weak tests if and only if **one** of the following alternatives holds.

1. A positive definite, trace-one metric passes all tests and is fixed by a five-row choice as above.
2. The two nonzero orthogonal rows have trace-one Gram sum and pass all projected tests, have the separating pair, and have a solution of the joint lift test for a completing vector $c$.

Necessity uses the maximizer. Sufficiency of the second alternative uses the exact linear lift equivalence, which need not preserve a prescribed pair of rows in the resulting spatial metric. For either branch, [recovery](../Arbitrary.lean) takes an invertible image of the whole list, then counts the extreme points of its hull. This can reduce the count. Full dimension is guaranteed by the origin and three unit coordinate vectors in the list.

Let $W(n)$ mean that one of these alternatives occurs for **some** rooted map and normalized list of length $n$. [ExtremeAudit.original](ExtremeAudit.lean) states $W(n)$ directly as existence with at most $n$ actual vertices, expanding the volume integral and the strict local maximum on the boundary. Thus $V_U=14$ iff $W(13)$ fails, using the [verified upper example](../Mattioni.lean). Also $V_U=13$ iff $W(13)$ holds and $W(12)$ fails. The fixed-tree statement specializes to all seven placements of a root on a thirteen-label path up to reversal. No completeness of an external residual list is assumed. Neither continuous branch has been exhausted.

## Testing a second projection on equalities alone

Fix any passing projected pair $a,b$ with a completing vector $c$, without assuming extremality. [SecondShadow](SecondShadow.lean) proves an equivalent test for the existence of a spatial metric. Find rows $d,e$ such that $a,b,d$ span space and

$$
L_i(d)+L_i(e)\le 0
$$

on just the equality steps of the first projection. The other steps impose no test on this second pair. One can even require $e=xa+yb$. Given the four LP variables above, take $d=c+Ca+Db$ and solve

$$
x^2-y^2=A-C^2+D^2,\qquad xy=B-CD.
$$

The real equations always have a solution, including when both right-hand sides vanish. Expanding at a tight step gives the LP inequality exactly. Conversely a failed lift gives a nonnegative quadratic form vanishing on $a,b$ and positive at $d$, contradicting the summed tests. Thus two feasible projections on distinct planes for the **same** centered list and parent map suffice to recover an actual solid in the rooted normalized setting.

[NormalStress](NormalStress.lean) gives the quantitative obstruction. Fix any nonzero $n$ perpendicular to both $a$ and $b$. Lift failure is equivalent to finding a subset $S$ of at most five tight non-root steps and nonnegative weights with

$$
\sum_{i\in S} q_i L_i(u)=(n\cdot u)^2
\quad\text{for every }u.
$$

The same weights work for every finite family of rows $u_j$. If $\sum_j L_i(u_j)\le\epsilon$ for $i\in S$, then $\sum_j(n\cdot u_j)^2\le\epsilon\sum_{i\in S}q_i$. In particular every exact passing pair lies in the original plane. The constant depends on the certificate. See [Peng's singular example and earlier four-variable test](https://gist.github.com/Magicalliuning/8e3cb4e778a508a866f2e43df5db5579/1cedf570b3315a08d3cc247f0d379d181fd5a30b).

## Which equalities are mandatory?

[ForcedRows](ForcedRows.lean) starts with any positive definite solution of a fixed tree. An off-root row is zero for **all** such solutions iff its negative is a nonnegative combination of at most five other off-root rows as linear forms on symmetric matrices. The same equality then holds for every symmetric solution of the linear inequalities. A single positive definite solution simultaneously makes every non-mandatory row strictly negative. This last assertion adds finitely many individual solutions. It does not require any one of the original solutions to have all these strict inequalities.

All these tests fix the actual volume centroid throughout. The [five-point example](../shadow-probe/README.md) illustrates why matching horizontal positions and a separate distribution of heights cannot replace this condition.

## Uniform control from uncentered coordinates

[BoxScale](BoxScale.lean), [BoxMotion](BoxMotion.lean) and [RowMotion](RowMotion.lean) work on the normalized lists. Suppose each coordinate of each raw label changes by at most $\delta$, with both lists still in the normalized class. No fixed triangulation, nonsingular shape derivative, or separation between labels is needed. Then

* each volume centroid coordinate changes by at most $35\delta$,
* each centered coordinate changes by at most $36\delta$,
* for every direction $u$ and every step, $L_i(u)$ changes by at most $225\delta\|u\|^2$.

The common coordinate tetrahedron contains the cube $[0,1/3]^3$. Contracting the second body about $(1,1,1)/6$ by $t=(1+6\delta)^{-1}$ puts it inside the first. Apply the volume change of variables to the two nonnegative affine functions $1\pm x_j$, comparing the larger mass after contraction with the smaller original body. The one-point centroid bound gives $-1/2\le G_j\le 3/4$. The two costs are bounded by $35\delta$ and $31\delta$, respectively, in the proof of the common bound. Finally expand the change of a product. The diameter and centered radius bounds give the factors 216 and 9.

## Keeping singular limits separate

[StrictPSD](StrictPSD.lean) proves a strict version of the underlying alternative. Failure for **all** positive semidefinite metrics of trace one is equivalent to a nonnegative combination of at most six rows with a common strictly positive lower bound times $\|u\|^2$ on every rank-one test $uu^T$. Compact separation and the spectral theorem handle both directions.

[Conditioned](Conditioned.lean) retains the original positive definite question by testing $I+kZ$ for nonnegative integers $k$ and trace-one positive semidefinite $Z$. Every positive definite solution is represented up to a positive scalar in this way for **all sufficiently large** $k$. For fixed $k$ the new rank-one row is

$$
kL_i(u)+\|u\|^2 x_i\cdot d_i.
$$

This gives a strict six-row test at each fixed $k$, without assuming one bound on the condition numbers of all possible witnesses. Excluding only finitely many values of $k$ cannot by itself prove nonexistence. For earlier work on contact conditions and continuous local exclusions see [Peng's note](https://gist.github.com/Magicalliuning/72354fcae2eb0a5ca2c8aecd1af86920/7620b7af23a4d33502eed80f55148e8950d662e4).

## What a finite box calculation can decide

[RobustRows](RobustRows.lean) bounds the change of each conditioned rank-one row by $225(k+1)\delta\|u\|^2$ when the raw vertex coordinates change by at most $\delta$. The dot-product error for the identity term is estimated directly in the ambient Euclidean norm. At a center, choose at most six non-root rows with nonnegative weights $q_i$ and prove that for every $u$ the weighted sum dominates $m\|u\|^2$. If

$$
m>225(k+1)\delta\sum_i q_i,
$$

the certificate excludes the specified map at this $k$ on the **entire closed box** of radius $\delta$ within the normalized domain. The supporting labels and weights are held fixed on that box. The spatial centroid varies with the solid.

[FiniteBoxes](FiniteBoxes.lean) proves necessity of finite covers as well. For any fixed root, rooted map and integer $k$, nonexistence of a passing list in the normalized domain at this $k$ is equivalent to the existence of a finite collection of these certificates whose open boxes cover that domain. Strict separation gives positive local radii. Compactness takes a finite subcover. The open boxes avoid any problem at adjoining faces.

In particular $n<V_U$ iff for **each** rooted map on $n$ labels and **every** $k$ there is such a cover. Failure of the existence of a cover at one $k$ and one rooted map yields a genuine solid with at most $n$ vertices. Failure of an attempted search for a cover does not imply this. The statement applies to each of the seven thirteen-label path roots. The covers in this theorem may have real data and the quadratic-form test ranges over all directions. No cover for the full thirteen-label domain is supplied here.

## Integer weights and a raw lattice

[GridReduction.originalCount](GridReduction.lean) proves the following statement with the actual vertex, volume and strict boundary predicates expanded. A solid with at most $n$ vertices exists if and only if the test below fails.

* For each root and rooted map on $n$ labels and each integer $k\ge 0$, there is a positive integer $N$ for which every normalized list with coordinates in $\{-N,\ldots,N\}/N$ passes the following check.
* At a given list use its true volume centroid. Select at most six off-root tests, with integer weights $q_i$ between 0 and $N$. Write $C=225(k+1)$. Require the quadratic form

$$
\sum_i q_i\left(k L_i(u)+\|u\|^2 x_i\cdot d_i\right)
-(6C+1)\|u\|^2
$$

  to be positive semidefinite. [ScalarPivot](ScalarPivot.lean) converts the direction quantifier to polynomial comparisons on six scalar entries, with explicit zero-pivot cases.

[IntegerRows](IntegerRows.lean) multiplies a positive local margin by a sufficiently large integer and rounds the weights down. The per-row cost of rounding is at most $C\|u\|^2$. The same integer weights work throughout the box. A finite cover therefore gives a uniform integer bound. In fact **all sufficiently large** $N$ pass at fixed $k$ when there is no solution at that $k$.

Conversely [VertexGrid](VertexGrid.lean) rounds raw labels at error at most $1/N$ while preserving the root and all three coordinate anchors. The worst loss in the quadratic form is at most $6C\|u\|^2$. This leaves a positive margin even when some selected tests have zero coefficients. The centroid itself is never rounded.

The search over lists, supports, weights and direction tests is finite for fixed $n,k,N$. The definitions here still evaluate the centroid of each lattice hull by its geometric definition. The theorem does not give one value of $N$ for every $k$, a practical runtime, or a successful thirteen-label cover. A failed search at a single mesh size would not yield a witness. The reversal in [pathGrid](GridReduction.lean) requires failure at **every** mesh size for one fixed $k$ and one path.

## Computing the volume centroid from the labels

[LexCenter.detCenter_eq](LexCenter.lean) removes the volume integral from evaluation at a finite full-dimensional hull. Take a label at the origin. Process it first and then use the sorted list of all labels. This fixes the tie breaking at repeated positions and coplanar faces.

For each four-set containing the root, take its other three labels $a,b,c$ in increasing order. Discard zero determinants. Write each $v_i$ in the resulting affine coordinates $B_i$, including the root coordinate and extending by zero outside the four-set. Keep the tetrahedron exactly when the first nonzero coordinate of $e_i-B_i$ in the specified order is negative for every $i$ with a nonzero difference. Here $e_i$ is the vector supported on label $i$ with value one there. For thirteen labels this visits at most $\binom{12}{3}=220$ tetrahedra per rooted list.

[LexTest](LexTest.lean) proves that these individual exchanges suffice. Every feasible infinitesimal change at an interior barycentric vector is a sum of nonnegative multiples of the outside exchanges. The exchange of a label belonging to the tetrahedron is zero. [ExchangeFrame](ExchangeFrame.lean) implements the affine coordinates by cofactors. [LexTetra](LexTetra.lean) proves that a selected full cell cannot have determinant zero. [LexCenter](LexCenter.lean) proves exact coverage and null overlaps in this explicit order, using the earlier [pulling argument](../Pull.lean).

For each kept four-set let $D=|\det(v_a,v_b,v_c)|$. The true centroid is

$$
G=\frac{\sum D(v_a+v_b+v_c)}{4\sum D}.
$$

The denominator is strictly positive. [IntegerExchange](IntegerExchange.lean) multiplies each exchange by the square of its determinant to obtain an integer test on integer inputs. This retains ties and works for either orientation. The formula requires no external list of faces.

## Integer volume and moment

[IntegerCenter](IntegerCenter.lean) sums the absolute integer determinants and the determinant-weighted corner sums over the selected four-sets. For any full-dimensional list of integer points with the root at the origin, the integer weight sum $W$ is strictly positive and the resulting integer vector $M$ satisfies $M=4W G$, where $G$ is the true uniform volume centroid. No supplied triangulation is used.

[LatticeScale](LatticeScale.lean) checks the root and three unit axes using lattice indices. For positive denominator $N$, it proves that the centered data in the integer hull are exactly $N$ times those in the normalized hull. This works through arbitrary changes in combinatorial type between distinct lattice inputs.

## The original question as an integer test

[DiscreteCount.originalDiscrete](DiscreteCount.lean) gives the count criterion directly in terms of a Boolean function of three natural numbers. The right side of the theorem expands the original strict frontier maximum, the extreme-point requirement, nonempty interior, and the normalized three-dimensional volume integral. In this section write $T(n,k,N)$ for `V13.Orbit.Motion.allI n k N`.

$$
\begin{aligned}
n<V_U &\iff \forall k\in\mathbb N\ \exists N>0,\ T(n,k,N)=\mathrm{true},\\
V_U\le n &\iff \exists k\in\mathbb N\ \forall N>0,\ T(n,k,N)=\mathrm{false}.
\end{aligned}
$$

* `belowFourteen` specializes the first line to $n=13$ using the verified fourteen-vertex upper example. `atThirteen` combines the first line at 12 with the second at 13.
* At fixed $k$ one common mesh size suffices for **all** roots and parent maps. If $n<V_U$, all sufficiently large $N$ work simultaneously for that $k$. A decreasing natural-valued rank can be replaced by one with values below $n$.
* The Boolean definitions use bounded finite types, integer sums, comparisons, determinants and lexicographic choices. [IntegerQuadratic](IntegerQuadratic.lean) includes singular pivots. [LatticeRows](LatticeRows.lean) proves that clearing the positive factor $4WN^2$ preserves the test. The coordinate hull, integral and arbitrary direction variables no longer appear on the Boolean side.
* The two outer natural-number quantifiers remain. This result does **not** assert a finite cutoff for the whole problem. The literal finite enumeration constructs extremely large finite types even for moderate parameters. It is a reference specification, not a practical exhaustive search at thirteen labels.

The proofs use no numerical acceptance criterion. In a separate executable smoke test, the expected outcomes were observed for a repeated-anchor simplex, for two neighboring choices of weights at a tetrahedron, and for the trivial one- and two-label meshes. Direct kernel reduction of the first two example computations did not close by definitional evaluation. [DiscreteProbe](DiscreteProbe.lean) now proves both examples using the geometric equivalences instead. The repeated anchor leaves the exact integer weight and first moment equal to 1 and $(1,1,1)$. For the coordinate tetrahedron, root zero, $k=1$, $N=2048$, and all three non-root steps pointing at the root, the trial with three weights of 1080 fails while the trial with three weights of 1081 passes. These refer to the selected certificate, not to the entire mesh. The executable smoke tests are not proof inputs.

## Ordering the labels

[RankOrder](RankOrder.lean) shows that the count problem on a nonempty list needs only the maps that fix label zero and attach every later label to an earlier one. Sorting by any decreasing rank preserves the generating hull, the volume integral and the simultaneous metric tests. One may set the root's own pointer to itself because no comparison is imposed there.

## A spacing filter for the integer test

[FilteredGrid](FilteredGrid.lean) gives an equivalent version for lists of length $n+1$. Check only forward parent maps, fix the root at zero, and require a mesh size $N>12000$. Skip a lattice center unless it has an ordered choice of eight labels beginning at the root with

$$
N<2000\left(\|a_i-a_j\|_1+6\right)
$$

for every distinct pair of selected indices. Here $a_i$ is the integer lattice point before dividing by $N$. The allowance of six covers a change of one per coordinate at both endpoints. The [spacing result](../separation/SpacingFilter.lean) shows that no actual witness can be hidden in the skipped region. The converse uses the earlier result for all sufficiently fine grids. Thus `V13.Orbit.Motion.fourteen` keeps the same two outer quantifiers, with `filtered 12` as its thirteen-label test. This is an exact filter, and literal enumeration remains far too large for practical use.

## A direct real-coordinate test

[V13.Orbit.Motion.raw13](RawCount.lean) gives an alternative without a free metric or a mesh parameter. Take a list of thirteen real positions with label zero at the origin and let $W$ and $M$ be the sum of absolute determinants and the corresponding weighted corner sum in [the exchange formula](#computing-the-volume-centroid-from-the-labels). Use an earlier parent for each non-root label. The existence of a list and parents satisfying

$$
W>0,\qquad (4Wv_i-M)\cdot(v_{p(i)}-v_i)\ge0\quad (i\ne0)
$$

is equivalent to $V_U\le13$. Positivity of $W$ is itself equivalent to nonempty interior on these anchored lists. No separate triangulation, lower bound of thirteen, general position, or extremality assumption on the supplied labels is needed. Repeated or redundant labels disappear when counting actual vertices. On any fixed choice of tetrahedra and determinant signs, the expressions in the comparisons are polynomials of degree at most five.

## A single compact parameter space without a prescribed tree

[V13.Orbit.Motion.continuous13](ContinuousTree.lean) gives a primal criterion for $V_U\le13$ on **one product of twelve four-dimensional boxes**. For $n+1$ labels start at $X_0=(1,0,0)$. At each later label $i$ choose $s_i\in[0,1]$ and $z_i\in[-1,1]^3$. Use $t=(n+1)s_i$ and compute

$$
b_j(t)=\prod_{0\le l<i,\ l\ne j}(t-l)^2,\qquad
P_i=\frac{\sum_{j<i} b_j(t)X_j}{\sum_{j<i} b_j(t)},\qquad
u_i=\frac{2 z_i}{1+\|z_i\|^2},\qquad
X_i=(u_i\cdot P_i)u_i .
$$

[Blend](Blend.lean) proves the denominator is positive and that each earlier label is selected at its index. [CubeMap](CubeMap.lean) proves the rational map covers the closed unit ball. [BallSteps](BallSteps.lean) proves that this parametrizes all weak steps, including zero and equality. Some earlier vertex has dot product with the child at least as large as the blend does. Thus every generated sequence has an ordinary earlier-parent map, and every such feasible sequence can be generated. [FixedRoot](FixedRoot.lean) uses an isometry after the normalization in [JointBalance](JointBalance.lean). No symmetry of a solution is imposed.

Calculate the integer-formula analogues $W,M$ over the **real** translated labels $v_i=X_i-X_0$ from the exchange formula. It remains to test

$$
W>0,\qquad M+4W X_0=0.
$$

The first condition enforces full dimension and the second imposes all three first moments together. There are no equality-edge exceptions. The theorem recovers an actual solid with at most the requested number of vertices, with the exact count criteria above applying as before.

### What remains to maximize

[ControlCompact](ControlCompact.lean) verifies continuity of all generated positions and compactness of the parameter box. [HullContinuity](HullContinuity.lean) proves continuity of integrals of continuous functions over the moving hull, including changes of faces and collapse to lower dimension. Away from the limiting frontier, strict separation proves eventual stability of membership. The frontier is null and dominated convergence applies locally.

Let $V$ be the volume of the generated hull and $F$ its **unnormalized** vector first moment about zero. [VolumeGoal](VolumeGoal.lean) maximizes $V$ on the controls with $F=0$, including zero as a default value. A positive maximum is equivalent to a genuine spatial solution. In particular $V_U=14$ iff the maximum for twelve controls is zero. In every fixed positive-volume band, nonexistence gives a uniform positive lower bound on $\|F\|$. No explicit uniform bound over vanishing volumes is presumed.

[CenterCorrection](CenterCorrection.lean) allows a direct candidate check with $V>0$ even at $F\ne0$. At every child require

$$
F\cdot(P_i-X_i)\le V(u_i\cdot P_i)^2(1-\|u_i\|^2).
$$

These inequalities compensate for the actual common centroid shift. Any passing control provides a witness. Conversely a witness can be encoded at $F=0$ and hence passes. Numerical searches and optimizers are not proof inputs.

## A single finite test for the stronger closed problem

[V13.Orbit.Motion.diagonal_iff](DiagonalComplete.lean) shows that the following conditions are equivalent at each label count $n$.

1. For every normalized list and rooted map, **no trace-one positive semidefinite metric** passes all weak tests.
2. For some integer $N>0$, the single Boolean test $T(n,N,N)$ returns true.

In fact the second condition then holds for every sufficiently large $N$. The two copies of $N$ serve as the metric parameter and the mesh denominator. In particular, **one successful diagonal test at 13 suffices to prove the answer 14**. This does not assert success at any particular denominator.

[NearestGrid](NearestGrid.lean) rounds coordinates with error at most $1/(2N)$. In the direction test, replacing the conditioned row at a rounded point by $N$ times the pure row at the original point costs at most $(225/2+9)\|u\|^2$. The factor 9 bounds the unconditioned identity contribution by the normalized diameter and centered radius estimates. The six weights sum to at most $6N$, so the existing threshold still leaves a positive margin. This proves [the implication back to the entire continuous domain](DiagonalBound.lean), even at singular matrices. For the converse, strict positive combinations on the closed problem give a local positive gap. Multiply by a sufficiently large integer, round the coefficients and take a finite subcover. The fixed integer combinations then work at every sufficiently fine diagonal mesh.

The closed problem includes passing projections which cannot be lifted. Failure of the diagonal tests alone does not certify a three-dimensional example. The earlier two-quantifier and compact-volume criteria retain exact equivalence to the original question without any extra assumption.

[DiagonalBoundary](DiagonalBoundary.lean) identifies the precise exception. Failure at every positive diagonal denominator is equivalent to the disjunction of (i) a genuine solid at or below the label count and (ii) a normalized rooted list with a trace-one projected pair, two independent tight tests, and a vertical certificate on at most five active steps preventing a lift for this list and map. The two alternatives may coexist at different configurations. The second alone cannot be used as a spatial witness. Equivalently, one successful diagonal test exists exactly when the desired nonexistence assertion holds **and** there is no such singular-only configuration.

## Replay

Prepare the Mathlib cache using [the parent project](../lakefile.toml). From that parent directory run `lake env bash extreme/replay.sh`. This compiles just the transitive source closure in [dependency order](sources.sha256). [Author checks](verification.txt) give the source hashes and transitive axioms of the new results from empty output directories using hash-matched prebuilt dependencies. Only successful module excerpts are included. There is no claim of independent review or platform acceptance.
