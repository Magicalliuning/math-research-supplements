import MonotoneFiber

/-!
# General-Dimension `MixBody` Closure for Balls, Cubes, Ellipsoids, Cones, and Frusta

Builds directly on `MonotoneFiber` (`ball_weighted_two`, `cube_weighted_two`,
`frustum_exact`, `monotone_fiber_two`) and `Closure`/`Pyramid`/`Examples` to
establish a reusable general-dimension `MixBody` algebra:

* Translation and affine invariance (`Weighted.translate`, `MixBody.translate`,
  `MixBody.affine`) for arbitrary `MixBody` families.
* `ball_mix`: every closed Euclidean unit ball `B_d ⊂ ℝ^d` (`d ≥ 1`) is a `MixBody`.
* `cube_mix`: every centered hypercube `[-1, 1]^d ⊂ ℝ^d` (`d ≥ 1`) is a `MixBody`.
* `ellipsoid_mix`: every full-dimensional ellipsoid in `ℝ^d` (`d ≥ 1`) is a `MixBody`.
* `Weighted.prod` closure for `Weighted _ 2 0` bases (`ball_prod_weighted_two`,
  `ball_cube_weighted_two`), unlocking `monotone_fiber_two` over arbitrary
  ball-product and cylinder bases.
* Explicit asymmetric general-dimension corollaries (`IsConvexBody`, `Asymmetric`,
  `¬ CompletelyMixable 2`, and `Exact n` for every `n ≥ D + 1`):
  - `ball_cone`: cones (pyramids) over Euclidean balls `B_d` (every `D = d + 1 ≥ 2`),
    which are themselves full `MixBody` objects (hence closed under further products,
    iterated pyramids, and frusta!);
  - `ball_frustum`: truncated cones (frusta) over Euclidean balls `B_d` (`D ≥ 2`);
  - `ball_simplex_pyramid`: pyramids over `B_p × Δ_q` (`D = p + q + 1 ≥ 3`);
  - `ball_simplex_frustum`: frusta over `B_p × Δ_q` (`D = p + q + 1 ≥ 3`);
  - `ball_product_pyramid`: pyramids over `B_p × B_q` (`D = p + q + 1 ≥ 3`);
  - `ball_cube_fiber_exact`: monotone concave fiber bodies over cylinders `B_p × [-1, 1]^q`
    (every `p ≥ 2, q ≥ 1`, exact threshold `n ≥ p + q + 2 = D + 1`).
-/

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
open Wang.MonotoneFiber
namespace Wang

section AffineClosure

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ G]
    {M : Measure E} [M.IsAddHaarMeasure] {N : Measure G} [N.IsAddHaarMeasure]
    {K : Set E}

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma body_translateE (h : Body K) (z : E) : Body ((fun x => z + x) '' K) := by
  refine ⟨h.1.image (continuous_const.add continuous_id), h.2.1.translate z, ?_⟩
  change (interior ((Homeomorph.addLeft z) '' K)).Nonempty
  rw [← Homeomorph.image_interior]
  exact h.2.2.image _

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
lemma uniform_translate (h : Body K) (M : Measure E) [M.IsAddHaarMeasure] (z : E) :
    (uniform M K).map (fun x => z + x) = uniform M ((fun x => z + x) '' K) := by
  have hp := measurePreserving_add_left M z
  have := h.prob M
  have : IsProbabilityMeasure ((uniform M K).map (fun x => z + x)) :=
    Measure.isProbabilityMeasure_map hp.measurable.aemeasurable
  have he : (M.restrict K).map (fun x => z + x) = M.restrict ((fun x => z + x) '' K) := by
    have hm := (h.1.image (show Continuous (fun x => z + x) by fun_prop)).measurableSet
    have hh := Measure.restrict_map (μ := M) hp.measurable hm
    rw [hp.map_eq, preimage_image_eq _ (add_right_injective z)] at hh
    exact hh.symm
  apply uniform_unique (a := (M K)⁻¹)
  rw [uniform, Measure.map_smul, he]

omit [FiniteDimensional ℝ E] in
lemma Weighted.translate {μ : Measure E} {m : ℕ} {c : E} (h : Weighted μ m c) (z : E) :
    Weighted (μ.map (fun x => z + x)) m (z + c) := by
  intro n w T ht hw hs
  apply (h w T ht hw hs).push (fun _ x => z + x) (fun _ => continuous_const.add continuous_id |>.measurable)
    (level_closed _ _).measurableSet
  intro x hx
  change ∑ i, w i • (z + x i) = (∑ i, w i) • (z + c)
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [show ∑ i, w i • x i = (∑ i, w i) • c from hx]

omit [FiniteDimensional ℝ E] in
theorem MixBody.translate (h : MixBody M K) (z : E) :
    MixBody M ((fun x => z + x) '' K) := by
  obtain ⟨hk, c, hc⟩ := h
  refine ⟨body_translateE hk z, z + c, ?_⟩
  rw [← uniform_translate hk M z]
  exact hc.translate z

omit [SecondCountableTopology E] [FiniteDimensional ℝ E] in
theorem MixBody.affine (h : MixBody M K) (N : Measure G) [N.IsAddHaarMeasure]
    (e : E ≃L[ℝ] G) (z : G) :
    MixBody N ((fun x => z + e x) '' K) := by
  have heq : (fun x => z + e x) '' K = (fun y => z + y) '' (e '' K) := by
    rw [image_image]
  rw [heq]
  exact (h.image N e).translate z

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma asymmetric_translateE (h : Asymmetric K) (z : E) :
    Asymmetric ((fun x => z + x) '' K) := by
  intro c hc
  apply h (c - z)
  intro x hx
  obtain ⟨y, hy, he⟩ := hc _ (mem_image_of_mem (fun x => z + x) hx)
  suffices (c - z) + (c - z) - x = y by rwa [this]
  have h1 : z + y = c + c - (z + x) := he
  exact eq_of_sub_eq_zero (by
    rw [show (c - z) + (c - z) - x - y = (c + c - (z + x)) - (z + y) by abel, h1, sub_self])

end AffineClosure

section BallCubeMix

/-- In dimension `1`, the closed unit ball `Metric.closedBall (0 : V 1) 1` coincides
with `cube 1 = [-1, 1]^1`. -/
lemma closedBall_one_eq_cube : Metric.closedBall (0 : V 1) 1 = cube 1 := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, cube, mem_ofPred_eq, mem_Icc]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have h1 : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [hsq, sq_abs]
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  rw [hnorm, abs_le]
  constructor
  · intro h i; fin_cases i; exact h
  · intro h; exact h 0

/-- For EVERY dimension `d ≥ 1`, the closed Euclidean unit ball `B_d ⊂ ℝ^d` satisfies
`Weighted (uniformOn B_d) 2 0`. -/
theorem ball_weighted_two_all {d : ℕ} (hd : 1 ≤ d) :
    Weighted (uniformOn (Metric.closedBall (0 : V d) 1)) 2 0 := by
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · rw [closedBall_one_eq_cube]
    exact cube_weighted_two (by decide)
  · exact ball_weighted_two hd2

/-- **Ball `MixBody` Theorem**: every closed Euclidean unit ball `B_d ⊂ ℝ^d` (`d ≥ 1`)
is a `MixBody` (hence closed under arbitrary products, pyramids, frusta, and affine maps). -/
theorem ball_mix {d : ℕ} (hd : 1 ≤ d) :
    MixBody volume (Metric.closedBall (0 : V d) 1) := by
  refine ⟨ball_body d, 0, ?_⟩
  rw [finrank_euclideanSpace_fin]
  exact Weighted.weaken (ball_weighted_two_all hd) (by decide) (by omega)

/-- **Hypercube `MixBody` Theorem**: every centered hypercube `[-1, 1]^d ⊂ ℝ^d` (`d ≥ 1`)
is a `MixBody`. -/
theorem cube_mix {d : ℕ} (hd : 1 ≤ d) :
    MixBody volume (cube d) := by
  refine ⟨cube_body d, 0, ?_⟩
  rw [finrank_euclideanSpace_fin]
  exact Weighted.weaken (cube_weighted_two hd) (by decide) (by omega)

/-- **Ellipsoid `MixBody` Theorem**: every full-dimensional ellipsoid in `ℝ^d` (`d ≥ 1`),
written as an invertible affine image of `B_d`, is a `MixBody`. -/
theorem ellipsoid_mix {d : ℕ} (hd : 1 ≤ d) (e : V d ≃L[ℝ] V d) (z : V d) :
    MixBody volume ((fun x => z + e x) '' Metric.closedBall (0 : V d) 1) :=
  (ball_mix hd).affine volume e z

end BallCubeMix

section GeneralDimCorollaries

/-- **Asymmetric Corollary C1 (`ball_cone`)**:
For EVERY `d ≥ 1` (dimension `D = d + 1 ≥ 2`), every cone (pyramid) over the
`d`-dimensional Euclidean unit ball `B_d` (in any invertible affine coordinates) is:
- a `MixBody` (hence itself closed under further products, pyramids, and frusta!),
- a full-dimensional convex body,
- strictly asymmetric and NOT `2`-completely mixable, and
- `n`-completely mixable (`Exact n`) for EVERY `n ≥ d + 2 = D + 1`. -/
theorem ball_cone {d : ℕ} (hd : 1 ≤ d) (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun p => z + e p) '' pyramid (Metric.closedBall (0 : V d) 1)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hh := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
  have hmix : MixBody volume ((fun p => z + e p) '' pyramid (Metric.closedBall (0 : V d) 1)) :=
    ((ball_mix hd).pyramid).affine volume e z
  have hnt : (Metric.closedBall (0 : V d) 1).Nontrivial :=
    body_nontrivial (ball_body d) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hasym : Asymmetric ((fun p => z + e p) '' pyramid (Metric.closedBall (0 : V d) 1)) := by
    rw [show (fun p => z + e p) '' pyramid (Metric.closedBall (0 : V d) 1) =
        (fun y => z + y) '' (e '' pyramid (Metric.closedBall (0 : V d) 1)) by rw [image_image]]
    exact asymmetric_translateE ((pyramid_asymmetric hnt).image e) z
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n (by omega)⟩

/-- **Asymmetric Corollary C2 (`ball_frustum`)**:
For EVERY `d ≥ 1` (dimension `D = d + 1 ≥ 2`) and every truncation `a ∈ (0, 1]`,
every truncated cone (frustum) over `B_d` is a convex body, strictly asymmetric,
not `2`-mixable, and `n`-completely mixable for EVERY `n ≥ d + 2 = D + 1`. -/
theorem ball_frustum {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) :
    let K := e '' frustum a (Metric.closedBall (0 : V d) 1)
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hm := ball_mix hd
  have hbody : IsConvexBody (e '' frustum a (Metric.closedBall (0 : V d) 1)) :=
    (Body.frustum_body hm.1 ⟨ha.1.le, ha.2⟩).image e
  have hnt : (Metric.closedBall (0 : V d) 1).Nontrivial :=
    body_nontrivial hm.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hasym : Asymmetric (e '' frustum a (Metric.closedBall (0 : V d) 1)) :=
    (frustum_asymmetric hm.1.1 hnt ha).image e
  refine ⟨hbody, hasym, not_two hbody hasym, fun n hn => ?_⟩
  exact frustum_exact hm ⟨ha.1.le, ha.2⟩ e (by rw [finrank_euclideanSpace_fin]; exact hn)

/-- **Asymmetric Corollary C3 (`ball_simplex_pyramid`)**:
For EVERY `p ≥ 1`, `q ≥ 1` (dimension `D = p + q + 1 ≥ 3`), every pyramid over
`B_p × Δ_q` (a Euclidean ball crossed with a full-dimensional simplex) is a `MixBody`,
strictly asymmetric, not `2`-mixable, and `n`-completely mixable for EVERY `n ≥ p + q + 2`. -/
theorem ball_simplex_pyramid {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (b : AffineBasis (Fin (q + 1)) ℝ (V q))
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p + q + 1)) :
    let K := e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, p + q + 2 ≤ n → Exact n K := by
  have h1 := Measure.prod.instIsAddHaarMeasure (volume : Measure (V p)) (volume : Measure (V q))
  have h2 := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    ((volume : Measure (V p)).prod (volume : Measure (V q)))
  have hbase : MixBody ((volume : Measure (V p)).prod (volume : Measure (V q)))
      (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b)) :=
    MixBody.prod (ball_mix hp) (simplex_mix hq b)
  have hmix : MixBody volume (e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))) :=
    hbase.pyramid.image volume e
  have hnt : (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b)).Nontrivial :=
    body_nontrivial hbase.1 (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)
  have hasym : Asymmetric (e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))) :=
    (pyramid_asymmetric hnt).image e
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n (by omega)⟩

/-- **Asymmetric Corollary C4 (`ball_simplex_frustum`)**:
For EVERY `p ≥ 1`, `q ≥ 1` and `a ∈ (0, 1]`, every frustum over `B_p × Δ_q` is a
convex body, strictly asymmetric, not `2`-mixable, and `Exact n` for EVERY `n ≥ p + q + 2`. -/
theorem ball_simplex_frustum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (b : AffineBasis (Fin (q + 1)) ℝ (V q))
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p + q + 1)) :
    let K := e '' frustum a (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))
    IsConvexBody K ∧ Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K) ∧
      ∀ n : ℕ, p + q + 2 ≤ n → Exact n K := by
  have h1 := Measure.prod.instIsAddHaarMeasure (volume : Measure (V p)) (volume : Measure (V q))
  have hbase : MixBody ((volume : Measure (V p)).prod (volume : Measure (V q)))
      (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b)) :=
    MixBody.prod (ball_mix hp) (simplex_mix hq b)
  have hbody : IsConvexBody (e '' frustum a (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))) :=
    (Body.frustum_body hbase.1 ⟨ha.1.le, ha.2⟩).image e
  have hnt : (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b)).Nontrivial :=
    body_nontrivial hbase.1 (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)
  have hasym : Asymmetric (e '' frustum a (Metric.closedBall (0 : V p) 1 ×ˢ convexHull ℝ (range b))) :=
    (frustum_asymmetric hbase.1.1 hnt ha).image e
  refine ⟨hbody, hasym, not_two hbody hasym, fun n hn => ?_⟩
  exact frustum_exact hbase ⟨ha.1.le, ha.2⟩ e (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)

/-- **Asymmetric Corollary C5 (`ball_product_pyramid`)**:
For EVERY `p ≥ 1`, `q ≥ 1`, every pyramid over `B_p × B_q` is a `MixBody`, strictly
asymmetric, not `2`-mixable, and `Exact n` for EVERY `n ≥ p + q + 2`. -/
theorem ball_product_pyramid {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p + q + 1)) :
    let K := e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ Metric.closedBall (0 : V q) 1)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, p + q + 2 ≤ n → Exact n K := by
  have h1 := Measure.prod.instIsAddHaarMeasure (volume : Measure (V p)) (volume : Measure (V q))
  have h2 := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    ((volume : Measure (V p)).prod (volume : Measure (V q)))
  have hbase : MixBody ((volume : Measure (V p)).prod (volume : Measure (V q)))
      (Metric.closedBall (0 : V p) 1 ×ˢ Metric.closedBall (0 : V q) 1) :=
    MixBody.prod (ball_mix hp) (ball_mix hq)
  have hmix : MixBody volume (e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ Metric.closedBall (0 : V q) 1)) :=
    hbase.pyramid.image volume e
  have hnt : (Metric.closedBall (0 : V p) 1 ×ˢ Metric.closedBall (0 : V q) 1).Nontrivial :=
    body_nontrivial hbase.1 (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)
  have hasym : Asymmetric (e '' pyramid (Metric.closedBall (0 : V p) 1 ×ˢ Metric.closedBall (0 : V q) 1)) :=
    (pyramid_asymmetric hnt).image e
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n (by omega)⟩

/-- Product of two `Weighted _ 2 0` bases is again `Weighted _ 2 0`, enabling
`monotone_fiber_two` over arbitrary products of Euclidean balls and hypercubes
(such as cylinders `B_p × [-1, 1]^q`). -/
theorem ball_cube_weighted_two {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Weighted (uniform ((volume : Measure (V p)).prod (volume : Measure (V q)))
      (Metric.closedBall (0 : V p) 1 ×ˢ cube q)) 2 (0, 0) := by
  have : IsProbabilityMeasure (uniformOn (Metric.closedBall (0 : V p) 1)) :=
    uniformOn_probability (ball_body p)
  have : IsProbabilityMeasure (uniformOn (cube q)) :=
    uniformOn_probability (cube_body q)
  rw [← uniform_prod (ball_body p) (cube_body q) volume volume]
  change Weighted ((uniformOn (Metric.closedBall (0 : V p) 1)).prod (uniformOn (cube q))) 2 (0, 0)
  exact Weighted.prod (ball_weighted_two_all hp) (cube_weighted_two hq)

/-- **Asymmetric Corollary C6 (`ball_cube_fiber_exact`)**:
For EVERY `p ≥ 1`, `q ≥ 1` (total dimension `D = p + q + 1 ≥ 3`) and ANY continuous,
concave, antitone width `g : [0, 1] → ℝ≥0` with `g 0 > 0`, the monotone concave fiber
body over the cylinder `B_p × [-1, 1]^q` is a convex body, **`Exact n` for EVERY
`n ≥ p + q + 2 = D + 1`**, and strictly asymmetric (not `2`-mixable) whenever `g 1 < g 0`. -/
theorem ball_cube_fiber_exact {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (hanti : AntitoneOn g (Icc (0:ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1)
    (e : (ℝ × V p × V q) ≃L[ℝ] V (p + q + 1)) (z : V (p + q + 1)) :
    let B := Metric.closedBall (0 : V p) 1 ×ˢ cube q
    let K := (fun p => z + e p) '' band (Icc (0:ℝ) 1) B g (fun _ => 0)
    IsConvexBody K ∧ (∀ n : ℕ, p + q + 2 ≤ n → Exact n K) ∧
      (g 1 < g 0 → Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K)) := by
  have h1m := Measure.prod.instIsAddHaarMeasure (volume : Measure (V p)) (volume : Measure (V q))
  have hB : Body (Metric.closedBall (0 : V p) 1 ×ˢ cube q) :=
    (ball_body p).prod (cube_body q)
  have h0B : ((0 : V p), (0 : V q)) ∈ Metric.closedBall (0 : V p) 1 ×ˢ cube q :=
    ⟨Metric.mem_closedBall_self zero_le_one, cube_zero_mem q⟩
  have hfr : Module.finrank ℝ (V p × V q) = p + q := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hnt : (Metric.closedBall (0 : V p) 1 ×ˢ cube q).Nontrivial :=
    body_nontrivial hB (by omega)
  have hm := monotone_fiber_two hB h0B (ball_cube_weighted_two hp hq) hc hv hanti h0 h1 e z
  dsimp only at hm ⊢
  rw [hfr] at hm
  exact ⟨hm.1, fun n hn => hm.2.1 n (by omega), fun hlt => hm.2.2 ⟨hnt, hlt⟩⟩

end GeneralDimCorollaries

end Wang
