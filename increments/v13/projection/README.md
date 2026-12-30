# Pair inequalities for the projected volume centroid

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

These lemmas concern the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). They develop a route to a height-independent test on a prescribed list of projected points. The minimum vertex count remains open.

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

[ScreenLayer.sumGaps](ScreenLayer.lean) gives a general comparison for a finite list of pairs of nonzero real numbers $p,q$ and slopes $a,b$. Count pairs of opposite signs. If for almost all thresholds $t$ outside the finite list of endpoints the count after replacing each pair by $(p(a-t),q(b-t))$ never exceeds the original count, the signed sum of $|a-b|$ is nonnegative. The sign is positive for original opposite pairs and negative for original same-side pairs. The proof integrates the differences of counts. The Lean hypothesis checks every threshold away from the listed endpoints.

The local formula alone does not justify a global sign after summing over cells. A geometric proof of the crossing comparison and its relation to the actual tetrahedral decomposition is needed.

## Prior work and replay

The pair expression comes from Peng's earlier stress-field work. See the [existing formalization of equilibrium and stress margins](https://github.com/Magicalliuning/math-research-supplements/blob/7321f2e5e1cc30a63c5a3e77cd8847db32f04a6c/increments/v13-core/StressField.lean). The relation between planar stresses and polyhedral lifts is classical. See [Rote and Schulz, Theorem 3](https://people.csail.mit.edu/schulz/papers/LoadResolving-long.pdf#page=8) for background. No priority claim is made.

Run `lake env bash projection/replay.sh` from the parent directory with the pinned Mathlib cache. The [manifest](sources.sha256) includes the transitive imports. [Author checks](verification.txt) record fresh output builds against hash-checked dependencies and the axioms of the indicated declarations. These checks are separate from platform review.
