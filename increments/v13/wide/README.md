# Projection and height bounds on moving point lists

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This directory treats continuous perturbations in the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). It builds on [the projected-pair theorem](../projection/README.md) and [height barriers](../heights/README.md). It does not establish the unrestricted minimum.

## Moving prices

[WideLift.Near.lower](WideLift.lean) is a sufficient oblique lower bound on the three-dimensional volume centroid. It applies throughout independent closed rectangles for the horizontal positions, with one label fixed, and to every full-dimensional lift. A price at one label is allowed to vary affinely with its two position errors. All labels move at the same time.

[WidePlane](WidePlane.lean) controls oriented areas. [WidePrice](WidePrice.lean) expands a pair inequality at its nominal positions, adding the first derivatives of the price and the determinant term before taking absolute values. It bounds all higher terms including the change in the product of the varying linear factor and the squared determinant. [WideCheck](WideCheck.lean) verifies that every triple keeps its strict orientation and that each signed pair margin pays for its variation. With these bounds the original volume theorem applies for every position in the boxes. The hypotheses are entirely in integer arithmetic.

[WideWalls](WideWalls.lean) checks five explicit inequalities for the moving thirteen-label example. Use the [nominal coordinates](../projection/Profile13.lean) in units of $Q=10^{10}$, holding the first position at $(1,0)$ after normalization. Vary each of the other 24 coordinates by at most $10^{-4}$. For the normalized horizontal centroid $(g,h)$ the certified inequalities are
$$
0.021\le g\le 0.35,\quad h\le0.185,\quad 4g-h\ge0.044,\quad -2g-h\ge-0.758.
$$
Linear programming supplied coefficients. The interval bounds and all signs are checked exactly.

## Replay

Run `lake env bash wide/replay.sh` in the parent directory with its pinned Mathlib environment. The [source manifest](sources.sha256) covers the imports. [Verification](verification.txt) records author checks in new output directories against hash-checked dependencies. No independent review, priority claim or platform acceptance is implied.
