# Excluding all heights and all roots at once

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

[HeightProof.reject](HeightProof.lean) gives a sufficient test for excluding **every** spatial rooted parent map for a fixed finite list of horizontal positions and a closed box for the horizontal volume centroid. The height coordinates are unrestricted. The test works for any list length of at least three. Full dimension is required for the actual solid. This is one reduction of the [vertex-count question](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron).

## Integer certificate

Let $P_i$ be the two horizontal coordinates of label $i$, $g$ the horizontal coordinates of the centroid and $t_i$ its signed vertical displacement from the centroid. Orient the vertical coordinate to have $t_r\ge 0$ at the root. For an allowed step from parent $j$ to child $i$,

$$
t_i(t_i-t_j)\le (P_i-g)\cdot(P_j-P_i)\le C_{ij}.
$$

[HeightBox](HeightBox.lean) takes the maximum of this affine function of $g$ on the given closed rectangle. It includes equality in the step. The following inequalities on a nonnegative table $A$ propagate the upper bound $A_j$ through the step. For every ordered pair $i\ne j$ check one of

$$
 A_j^2+4C_{ij}<0,
 \qquad
 A_j\le 2A_i\quad\text{and}\quad C_{ij}\le A_i(A_i-A_j).
$$

[HeightBarrier](HeightBarrier.lean) applies this once to $-t_i$, seeded at zero at the root, to get a lower bound $-L_i$ on every signed height. There is no dependence on the chosen parent map. For any tilt $u$ and positive multiplier $N$, a bound on $Nt_r$ follows from

$$
 4\max_g u\cdot g-u\cdot P_r+
 \text{sum of the three largest distinct-index values of }NL_j-u\cdot P_j .
$$

[HeightSides](HeightSides.lean) uses the [actual volume-centroid triple inequality](../ThreeLowest.lean) and an upper bound on this last sum by three times a threshold plus all positive excesses. A second propagation now bounds $|t_i|$ at every label. A non-root label with $A_j^2+4C_{ij}<0$ at every possible parent cannot be blocked. The checker allows one table and failed label for a specified root and another for all other roots simultaneously.

For background see [Peng's earlier computation on a different footprint](https://gist.github.com/Magicalliuning/d5bace3e2396fb514682c5058800d821/1070d422631539b3fc62faf524254ba8e1a4bcf2) and the [projection inequalities](../projection/README.md). This proof uses a static comparison of bounds along the tree. It does not need a guessed largest height, a height grid or a convergence argument for interval propagation.

## Verification

Use the parent's pinned Mathlib cache and run `lake env bash heights/replay.sh` there. See [dependencies and hashes](sources.sha256) and [author checks](verification.txt). Modules were checked in fresh output directories with the earlier dependencies checked by source hash. No independent review, platform acceptance or exact global minimum is claimed.
