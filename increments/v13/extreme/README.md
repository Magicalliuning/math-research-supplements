# Extremal metrics for prescribed blocking trees

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This is a reduction for the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). The exact minimum remains open here.

## The positive definite branch

Fix a finite list of points in three-space, a root and a parent map. Center at the uniform **volume** centroid of their convex hull. With centered child vector $x_i$ and child-minus-parent difference $d_i$, retain the non-strict inequalities $x_i^T M d_i\le 0$ at all non-root labels. Equality is allowed because the question uses strict boundary maxima.

[ExtremeMetric](ExtremeMetric.lean) intersects the tests with positive semidefinite symmetric metrics of trace one. A positive definite solution gives a point in this compact slice. Maximize the sum of squares of the six independent entries. At a maximizer no nonzero traceless direction preserving every tight test can stay inside the positive semidefinite cone for both signs of small displacement. Strict inequalities persist by finiteness. This is the midpoint identity for the sum of squares.

[SelectRows](SelectRows.lean) proves that whenever this maximizer is positive definite, **five distinct tight non-root labels** together with trace one determine the metric uniquely among all symmetric matrices. The selected equations need only be solved linearly. Check definiteness and all remaining inequalities separately. The five rows need not be the only active rows. A singular maximizer requires separate analysis.

This formalizes the metric perturbation argument in [Peng's earlier contact note](https://gist.github.com/Magicalliuning/1bfffbfe55e4cc4ce089e20745abe5d4/c76f0fac665fd1941ce9b42207b2dfb040054823) for a fixed parent map. A tight requested step need not be a radial contact with every other exit non-strict. No minimality, excluded-tree list, or genericity of positions is assumed in the five-row result. See [the underlying formal model](../README.md) and [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) for context.

## Replay

Prepare the Mathlib cache using [the parent project](../lakefile.toml). From that parent directory run `lake env bash extreme/replay.sh`. This compiles just the transitive source closure in [dependency order](sources.sha256). [Author checks](verification.txt) give the source hashes and transitive axioms of the new results from empty output directories using hash-matched prebuilt dependencies. Only successful module excerpts are included. There is no claim of independent review or platform acceptance.
