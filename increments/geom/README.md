# Couplings on variable sections and a reduction of Wang's problem

Liuning Peng · 29 December 2026 · Lean 4

We prove results for several families of asymmetric convex bodies and give an equivalent formulation of [Wang's Open Problem 5](https://arxiv.org/pdf/1411.6190#page=16). **The general case remains open in this development.** The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/cf4f644a8c586c1be922c73d55e6c4e995d32dd1/statements/finance-convex-body-complete-mixability.lean) asks for every dimension $d\ge2$ and every $n\ge d+1$. All results below use a single joint probability law. The uniform marginal is normalized ambient Lebesgue measure.

## One point in a sumset is enough

[Fully checked equivalence](src/DenseCylinder.lean). For each $K$ with volume centroid $c$ and $n\ge2$, the uniform law has an exact $n$-point coupling if and only if every compact subset $B$ of $K\times[0,1]$ satisfying

$$ n|B|>(n-1)|K| $$

contains $n$ points, with repetition allowed, whose sum is $(nc,n-1)$. Here $|B|$ is volume in one extra dimension. There is no convexity assumption on $B$.

The equivalent test for a **prescribed** closed set $A$ of permitted atoms only asks about $B$ that contain $(K\cap A)\times[0,1]$. The common marginal must then be dominated by the original normalized volume off $A$. This version directly applies to the steps of the contact reductions. The forward implication even covers a whole inner cylinder of sums. [Proof and precise scope](Cylinder.md).

## Finite choices in the cylinder

[Wang.Layer.letters_iff](src/FiniteAlphabet.lean) makes the preceding criterion discrete for each input. Use finitely many centres $S\subset K\times[0,1]$ and closed balls of a common radius $r>0$ about them in the maximum product metric. Assume their union lies in the cylinder and covers strictly more than $1-1/n$ of its volume. It suffices to select $n$ letters $(x_i,t_i)$, with repetitions, from $S$ and from $(A\cap K)\times\{1\}$, such that

$$ \left\|\sum_i x_i-nc\right\|\le nr,\qquad \sum_i t_i\ge n-1-nr. $$

For finite $A$ the alphabet is finite. Both errors disappear in the proof of sufficiency. The [volume and compactness argument](Cylinder.md#finite-alphabets) applies at every fixed $K,n,A$. No upper bound on the number of centres or lower bound on the radii is assumed.

## A finite geometric test equivalent to the whole question

[Wang.Width.finite_reduction](src/FiniteReduction.lean) proves the following equivalence. It suffices to take $n=d+1$ and check bounded full-dimensional intersections $P$ of finitely many closed half-spaces. Each bounding plane must touch $P$. Redundant supports are allowed. Take a finite list of linear forms $L_j$ from their normals and arbitrary offsets $t_j$, with repetition allowed, and define

$$ f(x)=\sum_j |L_j x-t_j|-\|x\|^2. $$

Among all tuples in $P$ of sum $nc_P$, keep only the points isolated by the sum equation together with all their active body and test hyperplanes. The remaining inequality is

$$ \min_{\text{isolated tuples}}\sum_{i=1}^n f(x_i)\ \le\ n\,\mathbb E_{U(P)} f. $$

The set in this minimum is [finite](src/PolyContacts.lean) for each input. The inequality is still required for **every** dimension, polytope and finite test list. This is a reduction, and the universal inequality remains open. [Proof, scope and sources](Widths.md).

## Relating the high-dimensional and finite geometric statements

[PointwiseEndpoint](src/PointwiseEndpoint.lean) proves in both directions that the joint measure on Euclidean space in the original problem is equivalent to a single-space, everywhere balanced realization in ordinary product coordinates. The latter uses normalized pullback of volume to the body for its coordinatewise centroid. The proof covers arbitrary dimensions and counts. It checks positive volume versus nonempty interior, both changes of coordinates, equality of centroids, and restriction to a full-measure set of samples.

[Wang.Pointwise.dimension_split](src/ThresholdBridge.lean) shows that for any integer $D\ge2$, Wang's problem is equivalent to the conjunction of the following two statements.

* For every $d\ge D$, the pointwise realization exists at $n=d+1$.
* For $2\le d<D$, the [finite geometric tests](Widths.md) hold at $n=d+1$.

At $D=9000$ the first form matches the mathematical output of Qiyu Fang and Mingxuan Wu's [realization9000](https://zenodo.org/records/25495153) at the critical count. The equivalent Euclidean formulation is the first step of [the merged coverage reduction](https://github.com/lefttosolve2/open-math-agents/pull/399384). The equivalence is checked on Lean 4.33.1. It takes no analytic theorem for granted. The file's last implication explicitly requires the high-dimensional input. It does not certify the separate Lean 4.35.0-rc3 development.

## A countertest for deleting offsets or the quadratic term

[Wang.SignTest.even_data_countertest](src/OffsetNecessity.lean) gives a nonuniform law on every invertible linear image of $[-1,1]^2$ whose mean is zero and whose density relative to normalized area is between $1/16$ and $31/16$. **Every measurable even observation** has exactly the same distribution under the two laws. Only the uniform law admits a three-point constant-sum coupling.

The same example passes the individual tuple tests if all offsets are fixed at zero, even retaining the quadratic. It also passes all the offset tests if the negative quadratic term is removed. [Derivation and precise scope](Sign.md). This separates the weakened tests for general distributions. It does not disprove the uniform-body conjecture.

## Fixed perimeter for every planar gauge and the full radial classification

For a compact convex planar body $D$ with $0$ in its interior, let $p$ be its Minkowski functional. Set $C=\{x:p(x)+p(-x)\le2\}$. [Wang.Perimeter.gauge_perimeter](src/GaugePerimeter.lean) gives three points with uniform area marginals on $C$, zero vector sum and $p$-perimeter exactly 2. If $D=-D$, then $C=D$. The general construction is obtained by a [compact limit](src/PerimeterLimit.lean) of polygonal couplings.

[Wang.Perimeter.radial_classification](src/GaugePerimeter.lean) gives the complete planar classification with a prescribed anchor. Let $K$ be any compact convex planar body with $0\in K$, including the case of a boundary anchor. There are three uniform points with almost surely constant sum $b$ and with scales $r_i\in[0,1]$ satisfying $X_i\in r_iK$ and $\sum_i r_i\le2$ almost surely **if and only if** one of these conditions holds.

* $K=-K$ and $b=0$.
* An invertible linear map takes $K$ to the solid coordinate triangle and $b$ to $(1,1)$.

Both alternatives have Lean constructions. [The necessity argument](Rigidity.md) and [the fixed-perimeter argument](Perimeter.md) concern an extra constraint beyond the original conjecture.

## A period-three construction with prescribed perimeter

Take $p$ to be the maximum of a nonempty finite family of real linear forms on $\mathbb R^2$ and assume $C=\{x:p(x)+p(-x)\le2\}$ is compact. The function $p$ can be asymmetric. [Wang.Perimeter.Fan.period_three](src/PolygonPerimeter.lean) constructs a measurable volume-preserving map $T$ on $C\times[0,2]$ up to null sets. Almost surely $T^3$ is the identity, and the planar projections $X,Y,Z$ of a uniform state and its next two iterates satisfy

$$ X+Y+Z=0,\qquad p(X)+p(Y)+p(Z)=2. $$

[polygon_perimeter](src/PolygonPerimeter.lean) gives the resulting joint probability law with all three marginals uniform on $C$. The marginal body is symmetric even when $p$ is asymmetric. [Construction and provenance](Perimeter.md).

## One coupling with simultaneous bounds in every coordinate

[Wang.Radial.capacity_coupling](src/SpareRows.lean) applies to different compact convex bodies $K_i\subseteq\mathbb R_+^d$, each containing the solid coordinate simplex $\{x\ge 0:\sum_j x_j\le1\}$. Let $d\ge1$, $T>0$, $0\le w_i\le T$ and $\sum_iw_i=(d+1)T$. There is a joint law of $Y_i\sim U(K_i)$ and scalar reserves $S_i\sim\mathrm{Beta}(1,d)$ satisfying, almost surely,

$$ \sum_i w_iY_{ij}\ge T \ \text{for every }j,\qquad \sum_i w_iS_i=T,\qquad Y_i\in(1-S_i)K_i,\qquad Y_i+S_iK_i\subseteq K_i. $$

All these inequalities hold on the same sample. The coordinate slices of $K_i$ may start above zero. For equal weights at the critical count $d+1$, every coordinate sum is at least one. The remaining problem is to attain prescribed vector sums. [Proof and limits](Orthant.md).

## Which planar triples can also satisfy the radial constraint?

Let $K\subset\mathbb R^2$ be compact and convex with nonempty interior, $0\in K$. Suppose $K\ne -K$. [Wang.Radial.radial_triple_iff](src/TripleRigidity.lean) classifies triples of uniform points with prescribed sum $b$ that also satisfy

$$ X_i\in r_i K,\quad 0\le r_i\le 1,\quad r_1+r_2+r_3\le2\quad\text{almost surely}.$$

Such a triple exists exactly when an invertible linear map takes $K$ to the solid coordinate triangle and $b$ to $(1,1)$. The scales may depend on the entire sample. No distribution of the scales is prescribed. The symmetric converse comes from the fixed-perimeter construction above.

The extra condition is forced by the preceding reserve construction at three unit weights. [Wang.Radial.square_contrast](src/RadialBoundary.lean) proves that the square $[0,1]^2$ has ordinary complete mixes for every $n\ge3$ and also has a three-row reserve coupling, yet no constant-sum triple satisfies that radial constraint about its corner. [Geometric proof](Rigidity.md).

## All counts for planar bodies with monotone half-width

[Wang.Strip.monotone_plane](src/MonotonePlane.lean) treats every invertible affine image of

$$K_g=\{(x,y):0\le x\le 1,\quad |y|\le g(x)\},$$

where $g$ is continuous, concave and nonincreasing on $[0,1]$, with $g(0)>0$ and $g(1)\ge0$. For every integer $n\ge3$ there is a joint probability law on $n$ points, with each marginal equal to normalized area and with sum $n$ times the area centroid almost surely. If $g(1)<g(0)$, the body has no centre of symmetry and two copies are impossible. The section midpoints are collinear. This hypothesis matters.

[Wang.Strip.half_disk](src/MonotonePlane.lean) specializes this to the closed unit half-disk $\{x\in\mathbb R^2:x_0\ge0,\ \|x\|\le1\}$ and proves the exact threshold three. The [proof guide](Planar.md) explains how the upper tail is handled without differentiability assumptions on the width. See [Kulhia's preprint](https://zenodo.org/records/25421222) and the earlier [board discussion by @JasonZhu314](https://lefttosolve.com/api/desk/board?problem=finance-convex-body-complete-mixability&since=3240838) for related constructions and an earlier argument for the half-disk.

## An explicit bound for arbitrary bodies

[Wang.explicit_count](src/GeometricBound.lean) gives a joint law with the exact sum for **every** full-dimensional compact convex body in dimension $d\ge1$ whenever

$$ n\ge d(d+1)^{d+1}. $$

[Wang.union_count](src/CentralUnion.lean) improves this bound. For any even integer $m$ with $d\le m\le n$, it suffices that

$$m(d^d+1)\le 2n(1-d/m)^d.$$

[Wang.difference_count](src/DifferenceBound.lean) gives another sufficient inequality, stronger in the dimensions tabulated below.

$$m(d+1)^d\le n(1-d/m)^d 2^d.$$

[Wang.adaptive_count](src/ReserveChoice.lean) improves the low-dimensional bounds by choosing between two numbers of reserve rows. These sufficient counts apply to every body, without an assumption on its shape. The sharp thresholds remain unresolved.

| Dimension | First reserve $m$ | Initial residual mass $r$ | Second reserve | All counts covered | Lean theorem |
|---|---|---|---|---|---|
| 2 | 6 | $32/25$ | 4 | $n\ge22$ | [planar_22](src/ReserveChoice.lean) |
| 3 | 10 | $63/25$ | 8 | $n\ge192$ | [spatial_192](src/ReserveChoice.lean) |
| 4 | 18 | $1601/500$ | 14 | $n\ge1540$ | [four_1540](src/ReserveChoice.lean) |

The growth in $d$ is much worse than in [Shmalo's linear bound](https://github.com/yspennstate/complete-mixability-linear-bound/blob/main/main.tex) and [Fang and Wu's high-dimensional result](https://zenodo.org/records/25495153). The present proof has no external analytic hypotheses.

A body-specific version is [Wang.sufficient_count](src/GeometricBound.lean). Let $S=K\cap(2c-K)$, with $c$ the centroid. It suffices that some even integer $m$ between $d$ and $n$ satisfies

$$ m|K|\le n(1-d/m)^d |S|. $$

The proof uses the nonnegative separating test from [Obstruction](src/Obstruction.lean). Start with $n-m+d$ units of barycentric mass on at most $d+1$ zero-cost points. [VertexReserve](src/VertexReserve.lean) removes $n-m$ unit entries, leaving mass $d$ at a barycentre $y\in K$. The remaining $m$ entries can be filled in reflected pairs about $w=(d/m)y+(1-d/m)c$. Their available region contains $(d/m)y+(1-d/m)S$. Integrating the tuple inequality over that region contradicts strict separation under the displayed condition. See [PairReserve](src/PairReserve.lean). Finally [CentroidDepth](src/CentroidDepth.lean) proves $c+(c-K)/d\subset K$ by shrinking the body toward a point and taking a limit. This gives $|S|\ge d^{-d}|K|$. Choosing $m=d(d+1)$ yields the first bound. For the improvement, shrink the union of $K$ and $2c-K$ about $c$ by $1/d$. Both pieces land in $S$. As the union has volume $2|K|-|S|$, it follows that $2|K|\le(d^d+1)|S|$.

For the second improvement, $c+(K-K)/(d+1)\subseteq S$ by convexity and the centroid inclusion. We prove the classical difference-body case $|K-K|\ge2^d |K|$ of Brunn–Minkowski directly. [Coordinate Steiner symmetrization](src/Steiner.lean) replaces each interval parallel to a chosen axis by its centred interval of the same length. [Volume is preserved](src/SteinerMeasure.lean) and the volume of the difference body cannot increase. After all coordinates have been treated, the resulting body is symmetric about zero, so its difference contains its double. [DifferenceVolume](src/DifferenceVolume.lean) proves this argument and transports it to Euclidean space.

### Rounding in two directions

For the adaptive argument choose $d-1<r<d$ and start with $k+r$ units of mass, where $k=n-m$. Either one can extract $k$ unit rows from the vertices, or the extraction stops with exactly one row missing. In the latter case the remaining $d+1$ weights are all below one and sum to $1+r$. [ReverseRounding](src/ReverseRounding.lean) rounds all of them up to one. This gives a longer prefix with $k+d$ entries and a deficit of mass $d-r$. The centroid inclusion converts the negative deficit to a positive residual mass $d(d-r)$. One can also drop a row, increasing the residual mass by one to obtain even reserve size.

For each of the two resulting choices with reserve size $M$ and error mass $R$, the comparison with the reflected intersection now requires

$$M|K|\le n(1-R/M)^d |S|.$$

The proof checks both possibilities with exact arithmetic using the difference-body estimate above. The choice between them may depend on the separating function.

## Asymmetric bodies

* [Wang.curved_sharp](src/Curved.lean) treats the following three-dimensional bodies for every $0\le a<1$, in any invertible linear coordinates.

  $$0\le t\le1,\qquad |x|\le 1-at,\qquad |y|(1-at)\le1-t.$$

  Every $n\ge3$ works and two copies are impossible. At three copies this goes below the dimension-plus-one threshold. The negative result at two copies is outside the question's range.
* [Wang.Widths.sharp](src/ThreeCopies.lean) proves the same count for rectangular sections with half-widths $r(t),s(t)$ continuous on the real line, concave on $[0,1]$, valued there in $[0,1]$, and satisfying $r(t)s(t)=1-t$. See [the geometric hypotheses](src/RectangleGeometry.lean). In the displayed example the second radius varies as $(1-t)/(1-at)$ on the height interval.
* [Wang.product_pyramid](src/Examples.lean) proves the requested count for the pyramid on a product of two arbitrary full-dimensional simplices of positive dimensions $p,q$. Its dimension is $d=p+q+1$. The conclusion includes convexity, nonempty interior, lack of a centre of symmetry, and the exact sum $n\int x\,dU(K)$ for every $n\ge d+1$. The square pyramid is also stated directly with the original mixability predicate.
* The underlying [weighted closure theorem](src/Pyramid.lean) accepts a base having the weighted property in [Closure](src/Closure.lean). It uses [coupling of the heights](src/Height.lean), [conditioning without a measurable choice of joint laws](src/FiberLift.lean), and the [volume identity](src/SectionVolume.lean). [Affine lower bounds on radii](src/Minorant.lean) allow separate transverse coordinates to be added while [removing one factor of the projected density](src/Profiles.lean) at each step.

## Reduction for arbitrary convex bodies

[Wang.reduction](src/Reduction.lean) proves an equivalence. Fix a body $K$ with centroid $c$ and use $n=d+1$. Consider an affinely independent set $A\subset K$ of at most $d+1$ points with $c\in\operatorname{conv}(A)$. These points need not be extreme in $K$. For each such set meeting the restriction below one may choose a different probability law $\nu$. It suffices to couple $n$ copies of $\nu$ inside $K$ with sum $nc$ and require only

$$\nu|_{K\setminus A}\ \le\ U(K).$$

Mass at the chosen vertices is unrestricted. The reverse implication uses the uniform law itself. [FreeVertices](src/FreeVertices.lean) proves the equivalence before the geometric restriction. [Contact](src/Contact.lean) and [Obstruction](src/Obstruction.lean) give the separation argument with an open neighbourhood of zeros for a nonnegative separating test.

The restriction [Scarce](src/Packing.lean) asks for an open neighbourhood $U$ of $A$ containing no balanced $n$-tuple in $K$. For any prefix of $n-2$ points in $K\cap U$ put $s=nc-\sum_i x_i$ and $L=K\cap(s-K)$. For all finite families of such lenses and all nonnegative coefficients with $\sum_j a_j1_{L_j}\le1$ almost everywhere in $K$, the sums $\sum_j a_j |L_j|$ must be bounded by one common $B<2|K|/n$. The [reflection identity](src/Reflection.lean) excludes the other cases. Constructing relaxed laws for all the remaining configurations is unresolved.

The cross-dimensional projection argument uses a cylinder in dimension $n-1$, as in [the earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/396694) and JasonZhu314's [board note 3240646](https://lefttosolve.com/api/desk/board?problem=finance-convex-body-complete-mixability&since=3240645). The separate lemma `split_at` takes a high-dimensional theorem as an explicit hypothesis. The unconditional equivalence uses no such input.

## Strengthening after the two-step reduction

[Wang.interior_reduction and Wang.full_only](src/FullContact.lean) let us restrict to **exactly** $d+1$ affinely independent points, all in the interior of $K$, with $c$ strictly inside their convex hull. The first theorem uses the packing restriction. The second theorem works at any fixed count $n=k+2$ with just the single-intersection tests $n|K\cap(s-K)|<2|K|$ for all prefixes in $A^k$. Thus the full-dimensional step H2 in [the merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/399162) would suffice by itself. Neither that step nor the full conjecture has been proved.

Here is why one can drop the lower-dimensional case. A separating test obtained earlier vanishes around its contact set. The centroid is interior to $K$. Move the points a short common fraction towards it, keeping them in the zero region. The resulting open region inside $K$ has the centroid in its convex hull. [Wang.open_simplex](src/OpenSimplex.lean) finds a finite subset of that region whose hull contains a neighbourhood of the centroid. Perturb the centroid to miss the boundaries of the finitely many sub-hulls, take a minimal simplex there, then translate its vertices back. Every vertex stays inside the open region. The separating test remains unchanged throughout.

## One small cover for every reflected pair

[Wang.cover_reduction](src/Cover.lean) restricts the required relaxed-law construction to simplices with the following additional property. Write $n=k+2$ and $\mu=U(K)$. There must exist an open neighbourhood $U$ of the vertices and a **single compact set** $C\subset K$ disjoint from $U$, of mass $\mu(C)<1/n$. For every prefix $p\in U^k$, and every pair $x,y\in K$ satisfying

$$x+y+\sum_i p_i=nc,$$

one has $x\in C$ or $y\in C$. This condition is necessary for the chosen obstruction in a failed body. It does not by itself disprove mixability. The residual hypothesis in the equivalence still requires the relaxed laws for every such simplex.

For the proof, normalize a separating test $g\ge0$ with positive minimum tuple cost $m$ and $\int g\,d\mu<m/n$. Take a barycentric coordinate $l$ of the contact simplex. For vertices in the prefix, $l(x)+l(y)$ equals $nl(c)$ modulo one. Consequently the sign of $\sin(2\pi(l(x)-nl(c)/2))$ flips under every one of the reflections, apart from a null union of hyperplanes. See [ReflectionColor](src/ReflectionColor.lean).

Use complementary cost thresholds $t$ and $m-t$ on the two colours. The [averaging argument](src/Threshold.lean) leaves a set of mass greater than $1-1/n$ containing no eligible pair for any vertex prefix. [LargeSet](src/LargeSet.lean) retains a compact subset, adds the vertices, and checks pair avoidance. Compactness allows a uniform thickening, so all prefixes sufficiently close to the vertices work simultaneously. The complement in $K$ gives the cover.

[The merged R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/399384) uses the compact pair-free formulation. Its high-dimensional input is an explicit hypothesis, alongside a low-dimensional construction problem. The equivalence in this repository requires no imported high-dimensional result.

## Why the permitted atoms may have to be tiny

[Wang.simplex_atom_limit](src/AtomLimit.lean) tests the reduction on every $d$-simplex $K$ at the critical count $n=d+1$, $d\ge 2$. For each $\varepsilon>0$ the theorem gives an interior contact simplex with vertex set $A$ and a compact pair-free set $B$ containing $A$ with $U(K)(B)>1-\varepsilon$ and $U(K)(B)>1-1/n$. Despite the absence of an explicit cap on the atoms at $A$, **every** feasible relaxed marginal $\nu$ for those vertices satisfies

$$\nu(A)<\varepsilon,\qquad |\nu(S)-U(K)(S)|<\varepsilon\quad\text{for every measurable }S.$$

The theorem also produces an exact coupling on this same body. Thus the existence of a large pair-free set cannot by itself disprove the conjecture. A construction requiring a uniform positive lower bound on the atomic mass would miss these configurations.

In barycentric coordinates choose a small positive vector $a$ with $a_0$ twice every other entry. Move the vertices to $a+(1-\sum a_i)e_j$. Their hull contains the centroid strictly. Use as $B$ the new vertices together with an inner core whose coordinates are all larger than $\sum a_i$. A balanced tuple in $B$ cannot use both a vertex and a core point, since one coordinate would exceed the total budget of one. A tuple entirely of new vertices is also impossible by the bias in coordinate zero. Therefore a row at a vertex forces at least one other row outside $B$. The union bound and off-vertex domination give $\nu(A)\le(n-1)(1-U(K)(B))$. See [the core calculation](src/SimplexCore.lean), [the new vertices](src/InnerVertices.lean) and [the tuple argument](src/SimplexBarrier.lean).

## Multiplicative Brunn–Minkowski, Milman–Pajor, monotone fibers, and planar quadrilaterals

[Unification.md](Unification.md) records four self-contained additions built on the `public20` base:

* [MultiplicativeBM](src/MultiplicativeBM.lean) proves 1D and $d$-dimensional Prékopa–Leindler (`Wang.BM.prekopa_leindler_one`, `Wang.BM.prekopa_leindler`) and multiplicative Brunn–Minkowski (`Wang.BM.mult_bm`) in `EuclideanSpace ℝ (Fin d)`.
* [MilmanPajor](src/MilmanPajor.lean) proves Milman–Pajor's central-section lower bound $2^{-d}|K|\le |K\cap(2c-K)|$ (`Wang.milman_pajor`), improving the unconditional general-$d$ count to $n\ge 3d(d+1)2^d$ (`Wang.milman_pajor_explicit`) and lowering the explicit thresholds in dimensions $4,5,6$ to $n\ge 631$ (`Wang.four_631`), $n\ge 2076$ (`Wang.five_2076`), and $n\ge 5825$ (`Wang.six_5825`).
* [MonotoneFiber](src/MonotoneFiber.lean) establishes 1D antitone density coupling (`antitone_density_joint`), exact complete mixability for frusta over arbitrary `MixBody` bases (`frustum_exact`, with asymmetric corollaries `simplex_frustum`, `product_frustum`, `cube_frustum`), `Weighted _ 2 0` for Euclidean balls $B_d$ ($d\ge 2$, via Haar-averaged orthogonal frames) and cubes $[-1,1]^d$, and complete mixability for monotone concave fiber bodies (`monotone_fiber_two`, `revolution_exact`) — yielding explicit asymmetric all-dimension ($D\ge 2$) corollaries for spherical caps (`spherical_cap_all_dim`), hemispheres (`hemisphere_all_dim`), and curved hyperboxes (`curved_box_all_dim`).
* [PlanarQuad](src/PlanarQuad.lean) proves `CompletelyMixable 3 (uniformOn K)` for every convex quadrilateral $K\subset\mathbb R^2$ (`Wang.Quad.convex_quadrilateral_three`), formalizing Grunspan's 6-tableau duality argument with zero computer certificates.

## All-copy planar quadrilaterals, `MixBody` affine/ball closure, and weighted antitone duality

[QuadrilateralsAndClosure.md](QuadrilateralsAndClosure.md) records three self-contained additions built on `public21`:

* [PlanarQuadAll](src/PlanarQuadAll.lean) settles Wang Problem 5 for **every** convex quadrilateral $K\subset\mathbb R^2$ and **every** $n\ge 3$ (`Wang.Quad.convex_quadrilateral_all`), extending $n=3$ to $n=4$ (`quad_exact_four`), $n=5$ (`quad_exact_five`), and all $n\ge 3$ via semigroup convolution (`Exact.add`, `exact_of_345`) with zero computer certificates.
* [MixClosure](src/MixClosure.lean) closes `MixBody` under arbitrary translations and invertible affine maps (`MixBody.translate`, `MixBody.affine`), upgrades every Euclidean ball $B_d$, hypercube $[-1,1]^d$, and ellipsoid ($d\ge 1$) to a full `MixBody` (`ball_mix`, `cube_mix`, `ellipsoid_mix`), and derives explicit asymmetric all-dimension corollaries (`ball_cone`, `ball_frustum`, `ball_simplex_pyramid`, `ball_simplex_frustum`, `ball_product_pyramid`, `ball_cube_fiber_exact`).
* [WeightedAntitone](src/WeightedAntitone.lean) proves the full weighted antitone-density coupling theorem (Wang–Wang 2016, Theorem 3.2: `antitone_density_weighted`) by direct finite-contact duality without weak limits, closing `MixBody` under arbitrary frusta (`MixBody.frustum`) and monotone concave fiber bodies over `Weighted _ 2 0` bases of dimension $d\ge 2$ (`MixBody.monotone_fiber`), yielding new `MixBody` corollaries (`spherical_cap_mix`, `hemisphere_mix`, `hemisphere_product`, `hemisphere_pyramid`).

## Provenance and verification

The project was developed with OpenAI Codex and Google Antigravity, which contributed mathematical arguments, Lean code and testing. See [Grid.md](Grid.md) for the purely integer lattice reductions (`Check` and `EnergyCutCheck`). No priority claim is made. Relevant prior work includes [Kulhia on explicit joint mixes and convex bodies](https://zenodo.org/records/25421222), [Shmalo on a linear bound](https://zenodo.org/records/25308811), [Grunspan on quadrilaterals](https://zenodo.org/records/25563853), and [Fang and Wu on high dimensions](https://zenodo.org/records/25495153). Their results are not assumed in these proofs.

The first twelve modules in [build order](modules.txt) reproduce dependencies from [Peng's simplex-cone development](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src/simplex-cone). The [statement definitions](src/Original.lean) and [ConeBase](src/ConeBase.lean) retain the three definitions from the statement credited to @nlhoahiep, blob `fb61d0ccf836f8178ab660908eee1d3d68f49f6c`. The expectation argument is from Peng's earlier Quadrature development. No unfinished upstream theorem is imported.

All 143 modules were rebuilt in an empty output directory with Lean 4.33.1 on Linux x86-64 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The 464 [axiom checks](src/Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. This is a local build and transitive axiom audit. There is no assertion of external acceptance.

With that Lean version and a prepared checkout of the pinned Mathlib and its compiled dependencies, run the following from this directory. Use absolute library paths.

```bash
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
for dep in "$MATHLIB"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
bash replay.sh
```

[replay.sh](replay.sh) checks [source hashes](SHA256SUMS), builds in a fresh directory, and compares the final output with [axioms.txt](axioms.txt).
