# Extremal metrics for prescribed blocking trees

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This is a reduction for the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). The exact minimum remains open here.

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

## Replay

Prepare the Mathlib cache using [the parent project](../lakefile.toml). From that parent directory run `lake env bash extreme/replay.sh`. This compiles just the transitive source closure in [dependency order](sources.sha256). [Author checks](verification.txt) give the source hashes and transitive axioms of the new results from empty output directories using hash-matched prebuilt dependencies. Only successful module excerpts are included. There is no claim of independent review or platform acceptance.
