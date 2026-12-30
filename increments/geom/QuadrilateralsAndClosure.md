# All Convex Quadrilaterals for All $n \ge 3$, Weighted Antitone Coupling (Wang–Wang Theorem 3.2), and Full `MixBody` Closure

This note records three self-contained Lean 4.33.1 + Mathlib modules added on top of the `public21` base (`4fd4812`). **Wang's Open Problem 5 remains open in general.** All proofs use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero computer certificates.

## 1. Complete Solution of Wang Problem 5 for Every Convex Quadrilateral and Every $n \ge 3$ (`PlanarQuadAll.lean`)

Building on the $n = 3$ critical case in `PlanarQuad.lean`:

* **Additive Composition (`Wang.Quad.Exact.add`, `Wang.Quad.exact_of_345`)**: if $K$ is both $n_1$- and $n_2$-completely mixable, independent product concatenation gives $(n_1 + n_2)$-complete mixability; hence `Exact 3`, `Exact 4`, and `Exact 5` imply `Exact n` for every $n \ge 3$.
* **Additive Triangle Coupling (`tri_additive_avg`)**: pure-integral formalization of Grunspan's additive triangle lemma on any non-degenerate triangle $T$, averaging two explicit $3 \times 3$ subtriangle tableaux over the $6$ vertex permutations without constructing auxiliary probability spaces.
* **Piecewise-Affine Chord Map (`quad_large_core`)**: handles $n = 4$ for $\alpha = 1 - 2l \ge 1/2$ (`quad_dual_large_four`) and $n = 5$ for $\alpha \ge 1/5$ (`quad_dual_large_five`).
* **Small Reflected Triangle Cases**:
  * `quad_dual_small_four`: 8 explicit 4-row tableaux on the star/fan partitions around $P$ and $Q_0$ covering $0 \le \beta \le \alpha \le 1/2$ (including the centrally symmetric parallelogram $\alpha = \beta = 0$).
  * `quad_dual_small_five`: 4 cyclic 5-row tableaux around $S = 2g$ covering $0 \le \beta \le \alpha \le 1/5$.
* **Main Theorem (`Wang.Quad.convex_quadrilateral_all`)**: for every convex quadrilateral $K = \operatorname{conv}\{A, B, C, D\} \subset \mathbb{R}^2$ (four vertices in cyclic order with linearly independent diagonals meeting in their open interiors) and **every** $n \ge 3$, `CompletelyMixable n (uniformOn K)` holds.

## 2. General-Dimension `MixBody` Algebra for Balls, Cubes, Ellipsoids, Cones, and Cylinders (`MixClosure.lean`)

* **Translation & Affine Closure**: `Wang.Weighted.translate`, `Wang.MixBody.translate`, and `Wang.MixBody.affine` close `MixBody` under arbitrary invertible affine maps.
* **Classical Bases Upgraded to Full `MixBody`**: `Wang.ball_mix` (all Euclidean unit balls $B_d$, $d \ge 1$), `Wang.cube_mix` (all hypercubes $[-1, 1]^d$, $d \ge 1$), and `Wang.ellipsoid_mix` (all full-dimensional ellipsoids, $d \ge 1$).
* **Explicit Asymmetric General-Dimension Corollaries** (`IsConvexBody`, `Asymmetric`, `¬ CompletelyMixable 2`, and `Exact n` for all $n \ge D + 1$):
  * `Wang.ball_cone` (cones/pyramids over $B_d$, themselves `MixBody`),
  * `Wang.ball_frustum` (truncated cones over $B_d$),
  * `Wang.ball_simplex_pyramid` & `Wang.ball_simplex_frustum` (pyramids and frusta over $B_p \times \Delta_q$),
  * `Wang.ball_product_pyramid` (pyramids over $B_p \times B_q$),
  * `Wang.ball_cube_fiber_exact` (monotone concave fiber bodies over cylinders $B_p \times [-1, 1]^q$ via `ball_cube_weighted_two`).

## 3. Weighted 1D Antitone Density Coupling (Wang–Wang Theorem 3.2) and Full `MixBody` Closure for Frusta and Monotone Fibers (`WeightedAntitone.lean`)

* **Self-Contained Duality Proof of Wang–Wang (2016) Theorem 3.2 (`Wang.WeightedAntitone.antitone_density_weighted`)**: for every continuous, nonnegative, antitone density $p$ on $[0, 1]$ with positive integral and mean $\mu$, and every $m \ge 2$ with $1 \le m\mu$, **`Weighted (law p) m μ`** holds (arbitrary nonnegative weights $w_i \in [0, T]$ summing to $m T$). The proof requires zero discretization or weak limits of measures: it maximizes the concave sum of tilted prefix-average minima $\Phi(a) = \sum_i \min_{t \in [0, 1]} (F_i(t) - a \lambda_i (t - 2\mu))$, extracts compactly convergent left/right contact points $s_i, t_i$ bracketing $2m\mu$, greedily switches coordinates into $[m\mu, 2m\mu]$, invokes `choose_lengths` + `weighted_test (m := 2)` + `avg_contact`, and finishes by `balance_mono`.
* **Unified Theorem C (`Wang.WeightedAntitone.MixBody.frustum`)**: for **any** `MixBody` $K$ (no symmetry required) and any truncation $a \in [0, 1]$, `frustum a K` is itself a **`MixBody`** — closing the `MixBody` algebra under arbitrary iterated frusta, products, pyramids, and affine maps.
* **Unified Theorem D (`Wang.WeightedAntitone.MixBody.monotone_fiber`)**: for **any** `Weighted (uniform M B) 2 0` base $B \subset E$ with $0 \in B$ and $\dim E \ge 2$ (total dimension $D \ge 3$), and any continuous, concave, antitone width $g : [0, 1] \to \mathbb{R}_{\ge 0}$ with $g(0) > 0$, the monotone fiber body `band [0, 1] B g 0` is itself a full **`MixBody`**.
* **Explicit New All-Dimension ($D \ge 3$) `MixBody` Corollaries**:
  * `spherical_cap_mix`: every closed spherical cap $C_{D, h}$ ($D \ge 3$, $h \in [0, 1)$) is a `MixBody`,
  * `hemisphere_mix`: every closed unit hemisphere $H_D$ ($D \ge 3$) is a `MixBody`,
  * `hemisphere_product`: Cartesian products $H_p \times H_q$ ($p, q \ge 3$) are `MixBody`, strictly asymmetric, not 2-mixable, and `Exact n` for every $n \ge p + q + 1$,
  * `hemisphere_pyramid`: pyramids/cones over hemispheres $H_d$ ($d \ge 3$) are `MixBody`, strictly asymmetric, not 2-mixable, and `Exact n` for every $n \ge d + 2$.

## Provenance

No priority claim is made for prior mathematical theorems: the order-$4$ and order-$5$ quadrilateral tableaux follow Grunspan (2025, Zenodo 25563853), and weighted joint mixability of decreasing densities goes back to Wang–Wang (2016, *Math. Oper. Res.* 41(3), Theorem 3.2). The finite-contact duality proof of `antitone_density_weighted` and all Lean 4.33.1 + Mathlib formalizations are self-contained and verified from scratch.
