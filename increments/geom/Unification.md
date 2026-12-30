# Multiplicative Brunn–Minkowski, Milman–Pajor, Monotone Fibers, and Convex Quadrilaterals

This note summarizes four verified modules added on top of the `public20` base in Lean 4.33.1 + Mathlib. **Wang's Open Problem 5 remains open in general.** All proofs are self-contained inside this development and use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Prékopa–Leindler and Multiplicative Brunn–Minkowski (`MultiplicativeBM.lean`)

* `Wang.BM.prekopa_leindler_one` and `Wang.BM.prekopa_leindler`: self-contained proofs of the 1D and $d$-dimensional Prékopa–Leindler inequality for bounded, compactly supported nonnegative measurable functions, proceeding via 1D Brunn–Minkowski (`bm_one`), layer-cake integration, and coordinate induction.
* `Wang.BM.mult_bm`: multiplicative Brunn–Minkowski in Euclidean space `EuclideanSpace ℝ (Fin d)` for measurable sets $A, B, C$ with $(1-\lambda)A + \lambda B \subseteq C$.

## 2. Milman–Pajor Central Ratio and Exponential High-Dimension Improvement (`MilmanPajor.lean`)

* `Wang.milman_pajor`: for every $d \ge 1$ and every compact convex body $K \subset \mathbb{R}^d$ with volume centroid $c$,
  $$2^{-d}\,|K| \le |K \cap (2c - K)|.$$
  The proof applies `mult_bm` to establish log-concavity of $u \mapsto |K \cap (2u - K)|$ (whose integral over $u$ equals $2^{-d}|K|^2$ and whose barycenter is $c$) and bounds its value at $c$ using a supporting linear functional at the barycenter.
* `Wang.milman_pajor_explicit`: plugging `milman_pajor` into the reserve framework (`ReserveChoice`) yields unconditional complete mixability for every full-dimensional compact convex body $K \subset \mathbb{R}^d$ whenever $n \ge 3 d (d+1) 2^d$, replacing the earlier super-exponential $d(d+1)^{d+1}$ bound.
* Explicit low-dimensional improvements via `adaptive_count`:
  * $d = 4$: $n \ge 631$ (`Wang.four_631`, down from $1540$),
  * $d = 5$: $n \ge 2076$ (`Wang.five_2076`, down from $15762$),
  * $d = 6$: $n \ge 5825$ (`Wang.six_5825`, down from $167292$).

## 3. General-Dimension Monotone-Fiber Unification (`MonotoneFiber.lean`)

This module extends the planar monotone-strip method (`MonotonePlane`) to arbitrary dimension $D \ge 2$:

* **1D Antitone Density Coupling (`Wang.MonotoneFiber.antitone_density_joint`)**: any continuous, nonnegative, antitone density $p$ on $[0, 1]$ with positive integral and mean $\mu$ admits an $n$-copy coupling with sum $n\mu$ for every $n \ge 2$ satisfying $1 \le n\mu$.
* **Unified Theorem A — Frusta over Arbitrary `MixBody` Bases (`Wang.MonotoneFiber.frustum_exact`)**: for any $d$-dimensional `MixBody` $K$ (no symmetry required) and any truncation parameter $a \in [0, 1]$, the frustum $\operatorname{frustum}(a, K)$ of dimension $D = d + 1$ is completely mixable for every $n \ge D + 1$. Explicit asymmetric corollaries in every dimension $D \ge 2$:
  * `simplex_frustum` (truncated simplices),
  * `product_frustum` (frusta over products of simplices),
  * `cube_frustum` (truncated hypercube pyramids).
* **Unified Theorem B — Monotone Concave Fiber Bodies (`Wang.MonotoneFiber.monotone_fiber_two`, `revolution_exact`)**:
  * Every Euclidean unit ball $B_d$ ($d \ge 2$, via Haar-averaged orthogonal polygon frames, `ball_weighted_two`) and hypercube $[-1, 1]^d$ ($d \ge 1$, `cube_weighted_two`) satisfies `Weighted (uniformOn B) 2 0`.
  * Consequently, any monotone concave fiber body $\{(t, x) : 0 \le t \le 1,\; x \in g(t) B\}$ over a `Weighted _ 2 0` base $B \subset \mathbb{R}^d$ is completely mixable for every $n \ge \max(4, d + 2)$ (matching the exact Wang threshold $D + 1$ for every $D = d + 1 \ge 3$).
  * Explicit asymmetric corollaries in **every** dimension $D \ge 2$ (combining $D = 2$ via `MonotonePlane` and $D \ge 3$ via `monotone_fiber_two`):
    * `spherical_cap_all_dim` (all closed spherical caps $\{x : x_0 \ge h,\; \|x\| \le 1\}$ for $h \in [0, 1)$),
    * `hemisphere_all_dim` (all closed unit hemispheres $\{x : x_0 \ge 0,\; \|x\| \le 1\}$),
    * `curved_box_all_dim` (all curved hyperboxes over $[-1, 1]^d$).

## 4. Every Convex Quadrilateral in $\mathbb{R}^2$ at the Critical Count $n = 3$ (`PlanarQuad.lean`)

* `Wang.Quad.quad_exact` and `Wang.Quad.convex_quadrilateral_three`: for every convex quadrilateral $K = \operatorname{conv}\{A, B, C, D\} \subset \mathbb{R}^2$ (four vertices in cyclic order whose diagonals are linearly independent and meet in their open interiors), `CompletelyMixable 3 (uniformOn K)` holds.
* The proof normalizes $K$ affinely to $Q(l, m) = \operatorname{conv}\{(-l,0),(0,-m),(1-l,0),(0,1-m)\}$ ($0 < l, m < 1$), reduces to the scalar dual via `Wang.scalar_exact`, and formalizes Grunspan's 6-tableau duality argument with zero computer certificates.

## Provenance

No claim of mathematical priority is made for classical or prior results: the central intersection inequality is Milman–Pajor (2000), the antitone density threshold goes back to Wang–Wang (2016), and the 6-tableau proof for planar quadrilaterals at $n = 3$ follows Grunspan (2025, Zenodo 25563853). All proofs here are independently formalized from scratch in Lean 4.33.1 + Mathlib without importing external axioms or computer certificates.
