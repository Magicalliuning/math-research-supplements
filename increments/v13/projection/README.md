# Pair inequalities for the projected volume centroid

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

These lemmas concern the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). They develop a route to a height-independent test on a prescribed list of projected points. The minimum vertex count remains open.

## A bound for every spatial lift of a projected list

[**ScreenLift.allHeights**](ScreenLift.lean) takes any finite list $v_i$ whose convex hull in three-space has nonempty interior. Fix a label $r$ and linear functionals $x,y$. The data for the test are just $p_i=(x(v_i-v_r),y(v_i-v_r))$. Assume no three distinct labels give collinear projected positions. The projection may have any number of interior labels.

For a real number $b$, find two real unknowns per projected label, collected as vectors $u_i$. Use the pair expression below. If the projected line through $p_i,p_j$ has labels strictly on both sides, require $S_{ij}\ge 0$. Otherwise require $S_{ij}\le0$. These are linear inequalities in the unknowns, including $b$ if it too is optimized. Then the **uniform spatial volume centroid** $G$ satisfies

$$
 x(G)\ge x(v_r)+b.
$$

This is a sufficient lower-bound certificate. It uses no height coordinates, no supplied triangulation and no assumed stress graph. The condition on triples is explicit. An infeasible certificate search would not establish a realizable lift.

[ScreenPair](ScreenPair.lean) proves the sign of the contribution summed over the tetrahedra incident with each pair. [ScreenCell](ScreenCell.lean) sums over ordered pairs inside one cell, counting each unordered pair twice. [ScreenLift](ScreenLift.lean) exchanges the two finite sums and applies the determinant formula for the actual volume centroid. Translation removes the condition that one input label is the origin.

## A single tetrahedron

Write $[p,q]$ for the planar determinant and $A(p,q,r)=[p,q]+[q,r]+[r,p]$ for oriented double area. Assign arbitrary vectors $u_i$ to the projected labels and put

$$
S_{ij}=(u_i-u_j)\cdot(p_i-p_j)-(x_i+x_j-4b)[p_i,p_j]^2,
$$

where $x_i$ is the first coordinate of $p_i$. In a tetrahedron whose first projected position is the origin and in which no three projections are collinear, [ScreenPlane.identity](ScreenPlane.lean) proves

$$
\sum_{i<j}\frac{-S_{ij}}{A(p_i,p_j,p_k)A(p_i,p_j,p_l)}
=\sum_i x_i-4b,
$$

where $k,l$ are the other two indices for each summand. Multiplication by the absolute spatial determinant gives a first-moment comparison for that tetrahedron.

## A signed layer identity

[ScreenLayer.sumGaps](ScreenLayer.lean) gives a general comparison for a finite list of pairs of nonzero real numbers $p,q$ and slopes $a,b$. Count pairs of opposite signs. If for all thresholds $t$ outside the finite list of endpoints the count after replacing each pair by $(p(a-t),q(b-t))$ never exceeds the original count, the signed sum of $|a-b|$ is nonnegative. The sign is positive for original opposite pairs and negative for original same-side pairs. The proof integrates the differences of counts. The Lean hypothesis checks every threshold away from the listed endpoints.

The local formula alone does not justify a global sign after summing over cells. The relation between the layer integral and the actual volume weights is a separate step.

## The incident sectors

[ScreenStar](ScreenStar.lean) works in the [lexicographic tetrahedral decomposition](../extreme/LexCenter.lean) of the actual solid. If a pair is present in one cell then every cell containing its midpoint contains both indices. [ScreenCone.directionCover](ScreenCone.lean) shows that the sectors of the incident tetrahedra cover the directions from the midpoint towards every point of the solid, modulo the shared edge. This follows by taking a small initial segment and using finiteness and closedness of the cells.

[ScreenRay](ScreenRay.lean) gives the uniqueness statement. If a direction with nonzero coordinates on both off-edge generators is prescribed in the quotient by two independent linear forms, at most one incident tetrahedron can realize it with strictly positive coefficients. The proof uses the lexicographic comparison in both directions. No assumption that the shared edge lies on the outer boundary is needed.

## Comparing two planes at an edge

For a transverse plane through an edge, count incident cells whose two off-edge generators have strictly opposite signs. [ScreenSlot](ScreenSlot.lean) proves the count is at most two for a plane missing the other generators. It associates each crossing with one of the two rays in the plane, modulo the edge. [ScreenCross](ScreenCross.lean) uses convex combinations in the actual solid to transfer a ray from one plane to another.

[ScreenCount.countLe](ScreenCount.lean) proves that if the first plane has labels strictly on both sides, its count is at least that of every independent second plane missing all off-edge generators. Both planes must miss those generators. The argument also handles edges in interior subdivisions and coplanar faces. This is the geometric comparison needed for the layer integral.

[ScreenMeasure](ScreenMeasure.lean) identifies the determinant in shared-edge coordinates with the original volume weight by translating the cell. [ScreenTurn](ScreenTurn.lean) gives a transverse functional and the scalar triple product identity used to compare slopes.

## Signs of the actual volume coefficients

Fix two distinct indices $i,j$ and write $e=v_j-v_i$. Take any linear functional $f$ vanishing on $e$, nonzero on the differences to the other two vertices of every incident tetrahedron. [ScreenSign](ScreenSign.lean) assigns the pair a total coefficient

$$
 W_{ij}=\sum_{T\supset\{i,j\}}\frac{-|\det_T|}{f(v_k-v_i)f(v_l-v_i)} .
$$

Here $k,l$ are the two remaining vertices of each tetrahedron. For a full-dimensional convex hull with one source label at the origin, `nonnegative` proves $W_{ij}\ge0$ if labels occur on both sides of the plane. Otherwise `nonpositive` proves $W_{ij}\le0$. Empty stars give zero. No assumption on incidence with the boundary, or on how many labels project to the interior, is needed.

To see the sign take $g(X)=\det(e,h,X)$ for an off-edge generator $h$ with $f(h)\ne0$. At a point $X$ relative to $v_i$ take the slope $g(X)/f(X)$. The absolute slope gap in each cell, divided by $|f(h)|$, is the absolute value of its summand. The threshold comparison uses the two planes defined by $f$ and $g-tf$. Integrating their crossing-count difference proves the sign.

## A 13-label illustration with arbitrary heights

[ScreenInteger](ScreenInteger.lean) implements exact integer checks of the preceding linear inequalities. [Profile13](Profile13.lean) gives a symmetric test list in the six-plus-six family, using the thirteen outline positions of Peng's earlier beam example. No additional projected labels are included. The scale is $Q=10^{10}$, with the front point at $(Q,0)$. A linear program proposed 13 auxiliary vectors, rounded before the integer check. The kernel checks all triples and every pair.

For any full-dimensional lift of this list, the actual uniform centroid has first coordinate **at least $Q/50$**. The bound requires neither symmetry of the heights nor a specified face lattice. It applies only to this projected list. Adding even one extra label requires another certificate. This lower bound alone does not exclude a spatial mono-unstable lift.

[ProfileTree](ProfileTree.lean) checks all root choices and all rooted parent maps on these projected positions. Every such map has some non-root comparison with a planar deficit of at least $Q^2/625$. The root at the front is handled by a subset of one arm selected by the sign of the second centroid coordinate. A label of minimal rank in that subset has to leave it. With a different root the front label itself supplies the deficit, using one-third support. Thus the pure planar weak inequalities fail for every lift.

For three spatial coordinates satisfying the orthonormal frame identity, an actual passing tree would require a vertex at vertical distance at least $2Q/25$ from the true centroid. Indeed the parent of the deficient label has to pay the deficit in the third coordinate. Completing a square gives the stated bound. This does not exclude all spatial heights. For an earlier computation on a different fixed projection see [Peng, all-height exclusion](https://gist.github.com/Magicalliuning/d5bace3e2396fb514682c5058800d821/1070d422631539b3fc62faf524254ba8e1a4bcf2).

## Prior work and replay

The pair expression comes from Peng's earlier stress-field work. See the [existing formalization of equilibrium and stress margins](https://github.com/Magicalliuning/math-research-supplements/blob/7321f2e5e1cc30a63c5a3e77cd8847db32f04a6c/increments/v13-core/StressField.lean). The relation between planar stresses and polyhedral lifts is classical. See [Rote and Schulz, Theorem 3](https://people.csail.mit.edu/schulz/papers/LoadResolving-long.pdf#page=8) for background. No priority claim is made.

Run `lake env bash projection/replay.sh` from the parent directory with the pinned Mathlib cache. The [manifest](sources.sha256) includes the transitive imports. [Author checks](verification.txt) record fresh output builds against hash-checked dependencies and the axioms of the indicated declarations. These checks are separate from platform review.
