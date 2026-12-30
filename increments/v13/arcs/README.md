# Integer bounds along a constrained weak path

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

The [vertex-count problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron) leads to paths of positions measured from the volume centroid. A weak step from $X$ to $Y$ means $Y\cdot Y\le X\cdot Y$. This directory gives a support test for all intermediate positions at once, with a prescribed rectangle for the last position. The overall vertex question remains open.

## A path of arbitrary length

Let $R,V$ be orthogonal vectors of the same positive norm. A path $X_0,\ldots,X_d$ starts at $R$. Its terminal position satisfies $32768 X_d=xR+yV$ for real $x,y$ in a closed rectangle with integer endpoints. Intermediate positions can use all three dimensions. No condition of strictness, planarity, or distinctness is imposed on the steps.

[ArcFold.plane](ArcFold.lean) takes one nonnegative integer multiplier per step, a positive integer scale, and an index $i$ from $1$ through $d$. If its Boolean check passes, then throughout this continuous family

$$
 a\|R\|^2 + (bR+cV)\cdot X_i\ge 0 .
$$

The more general [costCheck](ArcFold.lean) supports separate coefficients at every intermediate position in a single test. This is a sufficient certificate. No claim is made that every true inequality has such a certificate.

[ArcStep](ArcStep.lean) eliminates intermediate vectors successively. An integer row bounds the scaled partial cost from below by a constant times $\|R\|^2$, a linear functional of the current vector, and a multiple of its squared norm. Add a nonnegative multiple of the new weak step to the lower bound, complete one square, and clear the positive pivot. At the end, [ArcMinimum](ArcMinimum.lean) checks the two remaining univariate quadratics. It uses the stationary point only for a convex quadratic with its minimum in the interval. This also handles negative and zero final pivots and collapsed intervals.

This extends the [short-walk tests](../shortfan/README.md). Background on the homogeneous problem includes [Bozóki et al.](https://arxiv.org/abs/2401.17906v2) and earlier use of conditional support bounds in [0thomas's computational submission](https://github.com/lefttosolve2/open-math-agents/pull/375363). No priority claim is intended.

## Many integral tests on the same body

[ManyShell](ManyShell.lean) extends the two-center construction to any finite number of marked points in a centered chart. For each mark, contract the entire three-dimensional solid towards a preimage of the mark and integrate its own nonnegative polynomial on the portion outside that copy. The resulting integrals are separately nonnegative. The corresponding polynomial differences can be added even when the copies overlap. A negative constant dominating all terms of degree at least two then contradicts the two zero means, by exact interpolation and positivity of volume.

[ArcScene](ArcScene.lean) specifies the inputs for using these certificates on constrained arcs. It includes a rule for deducing a known chart point from two path inequalities at a common intermediate position. This follows by inclusion in the triangle formed by the origin, the root, and the intermediate point. The hypotheses for a particular arc must still be supplied.

## Six steps on one arm, one on the other

The D3Shell modules check the integral part of the cover for an observed path with arm lengths six and one. The terminal mark is at depth three on the longer side. The [first file](D3Shell0.lean) illustrates the data format and the [last file](D3Shell22.lean) ends at case 136. All 137 implications have been checked with the Lean kernel. There are 427 marked polynomial groups and 1,420 squared terms. These implications assume the listed support bounds and marked points. They do not by themselves rule out the path. Clarabel was used to propose the inequalities.

[ArcChecks](ArcChecks.lean) and [ArcGeometry](ArcGeometry.lean) discharge the geometric assumptions. The mark is reached by three steps. Every observed position must be within one step of the root, be the actual depth-two point, or be within three steps of the mark. Its normalized coordinates range over the whole half square. [D3Complete.full](D3Complete.lean) verifies a closed cover of 180 rectangles, with 31 rejected by reachability, 12 by support, and the 137 remaining ones by the integral inequalities. [ArcFour](ArcFour.lean) also supplies a four-step variant for other placements.

Combining this with the earlier [two possible positions](../shortfan/ShortPath.lean), [OnlyEndpoint.observedEndpoint](OnlyEndpoint.lean) leaves just **one root position** in a passing nonzero linear image with exactly eight true corners. Its weak tree on the corners must have a full seven-edge path starting at the root. The observation uses the original spatial volume centroid. The result permits additional labels hidden in projection. This is a restriction on observations and does not rule out a thirteen-vertex solid.

## Switching the mark on the last path

Write $x_i$ for the coordinate of the $i$th point in the root direction, in units of the root radius. [ArcTurn](ArcTurn.lean) gives the condition $x_3\le 2x_4+1$. For any nonpositive cut $b$ in units of $1/32768$, it therefore suffices to exclude two rectangles, using a different plane through the root for each.

* Take the fourth position as the mark when $x_4\ge b$ and allow a three-step tail.
* Otherwise take the third position, where $x_3\le 1+2b$, and allow a four-step tail.

Here $b$ denotes the normalized cut. The code takes its integer numerator. The earlier mark has radius at least one third of the root radius by one-third support. It cannot be axial on the second branch, including when the last step comparison is an equality. The [conditional nine-corner theorem](ArcCorner.lean) requires both full rectangle exclusions at a common cut. It is independent of any asserted census of thirteen-vertex trees.

[LateComplete](LateComplete.lean) verifies the fourth-position rectangle at $b=-1/8$. It uses 54 closed cells, with 10 rejected by the path constraints, 27 by support and 17 by integrals. This rules out every eight-corner path for which the fourth position has normalized axial coordinate at least $-1/8$. The other side uses a separate cover for the third position.

The earlier-mark side uses 132 further integral tests in [EarlyShell0](EarlyShell0.lean) through [EarlyShell21](EarlyShell21.lean). The required inequalities for 410 marked groups and 1,353 squared terms have been checked as implications. The 187 cells on this side comprise 37 reachability exclusions, 18 support exclusions and 132 applications of these integral tests.

[ArcSource](ArcSource.lean) recovers one-third support and the nonzero root from a nonzero linear map on any full-dimensional convex body with the given observed hull. It does not require the list of source vertices to be normalized.

## A joint integer check and a nine-corner bound

[ArcSheets](ArcSheets.lean) separates the local implications from the global covering test. Each split point is strictly inside the parent interval. Both child rectangles include that split point. At each leaf the checker compares all four integer endpoints with the actual domain of the local proof. [ArcJoint](ArcJoint.lean) runs one check for all 241 rectangles and uses the same signed integer cut $-4096$ in both coordinate systems. In particular the equality $x_4=-1/8$ belongs to the fourth-position test. Separating the local statements from the complete partition was inspired by [marcusbuffett's proof of A316317](https://github.com/lefttosolve2/open-math-agents/blob/4f7d5755813b779f86a5a792b94d9739b3017b08/proofs/oeis-a316317.lean). The geometric and integer tests here are specific to the volume-centroid problem.

[**NineView.anyImage**](NineView.lean) concludes that if a nonzero linear observation of a centered full-dimensional convex body has a finite generating family satisfying a weak parent tree with one root, its convex hull has **at least nine true corners**. Centering uses the original three-dimensional volume integral, even when the image is planar. The number of source vertices is unrestricted. The proof first retrieves a weak tree on true corners and then excludes every placement on an eight-corner path. In particular a passing planar observation at thirteen labels leaves room for at most four labels after choosing one representative per corner. The statement applies to singular observations as well as invertible ones. It does not exclude images with nine or more corners. The minimum for actual three-dimensional solids remains open.

## Replay

Use the pinned dependencies in the parent directory and run `lake env bash arcs/replay.sh` there. [Source hashes](sources.sha256) cover the imports. [Verification](verification.txt) records successful author checks in fresh output directories against hash-checked dependencies. No platform acceptance or independent review is claimed.
