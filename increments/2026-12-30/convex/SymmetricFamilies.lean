import SymmetricWeighted

/-!
# Explicit Asymmetric `MixBody` Families: `ℓ_p`-Balls, Zonotopes, and Thick 2D Strips

Built directly on `Wang.Symmetric` (`symmetric_weighted_two`, `symmetric_mix`,
`symmetric_cone_mix`, `symmetric_frustum_mix`, `symmetric_monotone_fiber_mix`) and
`Wang.WeightedAntitone` (`antitone_density_weighted`, `MixBody.frustum`):

1. **All `ℓ_p`-Balls (`1 ≤ p ≤ ∞`) in every dimension `d ≥ 1`**:
   - `lp_ball_mix`: `{x : V d | ‖WithLp.toLp p x.ofLp‖ ≤ 1}` is a full `MixBody`.
   - `lp_ball_cone_mix`, `lp_ball_frustum_mix`, `lp_ball_dome_mix`: every cone/pyramid,
     frustum, and curved dome over any `ℓ_p`-ball is a full `MixBody` (asymmetric cones
     are not `2`-mixable and satisfy `Exact n` for all `n ≥ d + 2`).
2. **All Full-Dimensional Zonotopes in every dimension `d ≥ 1`**:
   - `zonotope_mix`: every surjective linear image of `[-1, 1]^m` into `V d` is a `MixBody`.
   - `zonotope_cone_mix`, `zonotope_frustum_mix`, `zonotope_monotone_fiber_mix`: every
     cone/pyramid, frustum, and monotone concave fiber body (`d ≥ 2`) over ANY full-dimensional
     zonotope is a full `MixBody`.
3. **2D `MixBody` Upgrades (`D = 2`)**:
   - `trapezoid_mix`: every planar trapezoid `frustum a [-1, 1]` (`a ∈ [0, 1]`) is a 2D `MixBody`.
   - `monotone_strip_thick_mix`: every planar monotone concave strip
     `{(t, y) : t ∈ [0, 1], |y| ≤ g(t)}` with `g 0 > 0` and `g 0 ≤ 3 * g 1` is a full 2D `MixBody`
     (allowing arbitrary Cartesian products, pyramids, and frusta over curved 2D strips!).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal Pointwise

namespace Wang.Symmetric

/-! ## Section 1: All `ℓ_p`-Balls (`1 ≤ p ≤ ∞`) and Their Asymmetric Cones/Frusta/Domes -/

section LpBalls

/-- The closed unit `ℓ_p`-ball inside `V d` (`1 ≤ p ≤ ∞`). -/
def lpBall (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (V d) :=
  {x : V d | (WithLp.toLp p x.ofLp : PiLp p (fun _ : Fin d => ℝ)) ∈ Metric.closedBall 0 1}

private def lpEquiv (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PiLp p (fun _ : Fin d => ℝ) ≃L[ℝ] V d :=
  (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d => ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

private lemma lpBall_eq_image (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpBall d p = lpEquiv d p '' Metric.closedBall (0 : PiLp p (fun _ : Fin d => ℝ)) 1 := by
  ext x; constructor
  · intro hx
    refine ⟨WithLp.toLp p x.ofLp, hx, ?_⟩
    ext i; rfl
  · rintro ⟨y, hy, rfl⟩
    have heq : (WithLp.toLp p (lpEquiv d p y).ofLp : PiLp p (fun _ : Fin d => ℝ)) = y := by
      ext i; rfl
    change (WithLp.toLp p (lpEquiv d p y).ofLp : PiLp p (fun _ : Fin d => ℝ)) ∈ Metric.closedBall 0 1
    rwa [heq]

lemma lpBall_body (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsConvexBody (lpBall d p) := by
  rw [lpBall_eq_image d p]
  refine ⟨(isCompact_closedBall (0 : PiLp p (fun _ : Fin d => ℝ)) 1).image (lpEquiv d p).continuous,
    (convex_closedBall (0 : PiLp p (fun _ : Fin d => ℝ)) 1).linear_image (lpEquiv d p).toLinearMap,
    ?_⟩
  change (interior ((lpEquiv d p).toHomeomorph '' Metric.closedBall 0 1)).Nonempty
  rw [← Homeomorph.image_interior]
  exact ⟨lpEquiv d p 0, mem_image_of_mem _
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one))⟩

lemma lpBall_sym (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : V d) :
    x ∈ lpBall d p ↔ -x ∈ lpBall d p := by
  simp only [lpBall, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hneg : (WithLp.toLp p (-x).ofLp : PiLp p (fun _ : Fin d => ℝ)) =
      -(WithLp.toLp p x.ofLp : PiLp p (fun _ : Fin d => ℝ)) := by ext i; rfl
  rw [hneg, norm_neg]

/-- Every closed unit `ℓ_p`-ball (`1 ≤ p ≤ ∞`, `d ≥ 1`) is a full `MixBody`. -/
theorem lp_ball_mix {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MixBody volume (lpBall d p) :=
  symmetric_mix hd (lpBall_body d p) (c := 0) (by simpa using lpBall_sym d p)

/-- Every cone/pyramid over any `ℓ_p`-ball (`1 ≤ p ≤ ∞`, `d ≥ 1`) is an asymmetric `MixBody`,
not `2`-mixable, and `Exact n` for every `n ≥ d + 2`. -/
theorem lp_ball_cone_mix {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun x => z + e x) '' pyramid (lpBall d p)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K :=
  symmetric_cone_mix hd (lpBall_body d p) (c := 0) (by simpa using lpBall_sym d p) e z

/-- Every frustum over any `ℓ_p`-ball (`1 ≤ p ≤ ∞`, `d ≥ 1`) is a full `MixBody`. -/
theorem lp_ball_frustum_mix {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) '' MonotoneFiber.frustum a (lpBall d p)) :=
  symmetric_frustum_mix hd (lpBall_body d p) (c := 0) (by simpa using lpBall_sym d p) ha e z

/-- Every curved dome `{(t, y) : t ∈ [0, 1], ‖y‖_p ≤ √(1 - t)}` over any `ℓ_p`-ball
(`1 ≤ p ≤ ∞`, `d ≥ 2`) is a full `MixBody`. -/
theorem lp_ball_dome_mix {d : ℕ} (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) ''
      band (Icc (0 : ℝ) 1) (lpBall d p) (fun t => Real.sqrt (1 - t)) (fun _ => 0)) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (1 - t)) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t)).continuousOn
  have hanti : AntitoneOn (fun t : ℝ => Real.sqrt (1 - t)) (Icc 0 1) :=
    fun _ _ _ _ hle => Real.sqrt_le_sqrt (by linarith)
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => Real.sqrt (1 - t)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    change a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y) ≤ Real.sqrt (1 - (a * x + b * y))
    rw [hlin]
    have hnn : 0 ≤ a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y) := by positivity
    refine (Real.le_sqrt hnn (by positivity)).mpr ?_
    have hsq : (a * Real.sqrt (1 - x) + b * Real.sqrt (1 - y)) ^ 2 =
        a ^ 2 * (1 - x) + b ^ 2 * (1 - y) + 2 * a * b * (Real.sqrt (1 - x) * Real.sqrt (1 - y)) := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt h1y]; ring
    have hgm : 2 * Real.sqrt (1 - x) * Real.sqrt (1 - y) ≤ (1 - x) + (1 - y) := by
      have h0 := sq_nonneg (Real.sqrt (1 - x) - Real.sqrt (1 - y))
      rw [sub_sq, Real.sq_sqrt h1x, Real.sq_sqrt h1y] at h0; linarith
    nlinarith [hsq, hgm, mul_le_mul_of_nonneg_left hgm (mul_nonneg ha hb)]
  exact symmetric_monotone_fiber_mix hd (lpBall_body d p) (lpBall_sym d p)
    hcont hconc hanti (by norm_num) (by norm_num) e z

end LpBalls

/-! ## Section 2: Full-Dimensional Zonotopes and Their Asymmetric Cones/Fibers -/

section Zonotopes

/-- Centered zonotope generated by a linear map `T : (Fin m → ℝ) →L[ℝ] V d`:
the Minkowski sum of the `m` segments `[-T e_i, T e_i]`, i.e., `T '' [-1, 1]^m`. -/
def zonotope {d m : ℕ} (T : (Fin m → ℝ) →L[ℝ] V d) : Set (V d) :=
  T '' (Set.univ.pi fun _ : Fin m => Icc (-1 : ℝ) 1)

lemma zonotope_body {d m : ℕ} {T : (Fin m → ℝ) →L[ℝ] V d} (hsurj : Function.Surjective T) :
    IsConvexBody (zonotope T) := by
  let Q : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m => Icc (-1 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQ_conv : Convex ℝ Q := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1
  have h0Q : (0 : Fin m → ℝ) ∈ interior Q := by
    have hsub : (Set.univ.pi fun _ : Fin m => Ioo (-1 : ℝ) 1) ⊆ Q :=
      Set.pi_mono fun _ _ => Ioo_subset_Icc_self
    have hopen : IsOpen (Set.univ.pi fun _ : Fin m => Ioo (-1 : ℝ) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    exact interior_maximal hsub hopen (fun _ _ => ⟨by norm_num, by norm_num⟩)
  refine ⟨hQ_comp.image T.continuous, hQ_conv.linear_image T.toLinearMap, ?_⟩
  obtain ⟨S, hTS⟩ := T.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hS_cont : Continuous S := S.continuous_of_finiteDimensional
  have hopen_pre : IsOpen (S ⁻¹' interior Q) := isOpen_interior.preimage hS_cont
  have hsub : S ⁻¹' interior Q ⊆ zonotope T := by
    intro y hy
    refine ⟨S y, interior_subset hy, ?_⟩
    exact LinearMap.congr_fun hTS y
  exact ⟨0, interior_maximal hsub hopen_pre (by simp [h0Q])⟩

lemma zonotope_sym {d m : ℕ} (T : (Fin m → ℝ) →L[ℝ] V d) (x : V d) :
    x ∈ zonotope T ↔ -x ∈ zonotope T := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨-u, fun i _ => ?_, map_neg T u⟩
    have hi := hu i (mem_univ i)
    change -u i ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨-u, fun i _ => ?_, ?_⟩
    · have hi := hu i (mem_univ i)
      change -u i ∈ Icc (-1 : ℝ) 1
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · rw [map_neg, h, neg_neg]

/-- Every full-dimensional zonotope in `V d` (`d ≥ 1`) is a full `MixBody`. -/
theorem zonotope_mix {d m : ℕ} (hd : 1 ≤ d) {T : (Fin m → ℝ) →L[ℝ] V d}
    (hsurj : Function.Surjective T) :
    MixBody volume (zonotope T) :=
  symmetric_mix hd (zonotope_body hsurj) (c := 0) (by simpa using zonotope_sym T)

/-- Every cone/pyramid over ANY full-dimensional zonotope (`d ≥ 1`) is an asymmetric
`MixBody`, not `2`-mixable, and `Exact n` for all `n ≥ d + 2`. -/
theorem zonotope_cone_mix {d m : ℕ} (hd : 1 ≤ d) {T : (Fin m → ℝ) →L[ℝ] V d}
    (hsurj : Function.Surjective T) (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun x => z + e x) '' pyramid (zonotope T)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K :=
  symmetric_cone_mix hd (zonotope_body hsurj) (c := 0) (by simpa using zonotope_sym T) e z

/-- Every monotone concave fiber body over ANY full-dimensional zonotope (`d ≥ 2`) is a `MixBody`. -/
theorem zonotope_monotone_fiber_mix {d m : ℕ} (hd : 2 ≤ d) {T : (Fin m → ℝ) →L[ℝ] V d}
    (hsurj : Function.Surjective T) {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0 : ℝ) 1) g) (hanti : AntitoneOn g (Icc (0 : ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1) (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    MixBody volume ((fun x => z + e x) '' band (Icc (0 : ℝ) 1) (zonotope T) g (fun _ => 0)) :=
  symmetric_monotone_fiber_mix hd (zonotope_body hsurj) (zonotope_sym T) hc hv hanti h0 h1 e z

end Zonotopes

/-! ## Section 3: 2D `MixBody` Upgrades (Trapezoids and Thick Monotone Concave Strips) -/

section PlanarMixUpgrades

/-- Every planar trapezoid `frustum a [-1, 1]` (`a ∈ [0, 1]`) is a full 2D `MixBody`. -/
theorem trapezoid_mix {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (e : (ℝ × ℝ) ≃L[ℝ] V 2) (z : V 2) :
    MixBody volume ((fun x => z + e x) '' MonotoneFiber.frustum a (Icc (-1 : ℝ) 1)) := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hseg : MixBody (volume : Measure ℝ) (Icc (-1 : ℝ) 1) :=
    ⟨segment_body, 0, by rw [Module.finrank_self]; exact segment_weighted⟩
  exact (WeightedAntitone.MixBody.frustum hseg ha).affine volume e z

/-- **2D Thick Monotone Strip `MixBody` Theorem**:
Every planar monotone concave strip `{(t, y) : 0 ≤ t ≤ 1, |y| ≤ g t}` with
`g 0 > 0` and `g 0 ≤ 3 * g 1` (i.e. `g 1 ≥ g 0 / 3`) is a full **2D `MixBody`**!
This closes the 2D `MixBody` gap whenever the narrow end is at least one-third
of the wide end, allowing arbitrary products, pyramids, and frusta over curved 2D strips. -/
theorem monotone_strip_thick_mix {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) (hv : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    (hanti : AntitoneOn g (Icc (0 : ℝ) 1)) (h0 : 0 < g 0) (hthick : g 0 ≤ 3 * g 1)
    (e : (ℝ × ℝ) ≃L[ℝ] V 2) (z : V 2) :
    MixBody volume ((fun x => z + e x) ''
      band (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) g (fun _ => 0)) := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have h1 : 0 ≤ g 1 := by linarith
  let clamp (t : ℝ) : ℝ := max 0 (min 1 t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 := by
    unfold clamp; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
    unfold clamp; rw [min_eq_right ht.2, max_eq_right ht.1]
  let r (t : ℝ) : ℝ := g (clamp t) / g 0
  have hre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r t = g t / g 0 := by
    simp [r, hclamp_eq ht]
  have hr : Strip.Width r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hcc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      exact (hc.comp_continuous hcc hclamp_mem).div_const (g 0)
    · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
      rw [hre _ hx, hre _ hy, hre _ hxy]
      simp only [smul_eq_mul]
      have hgv := hv.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hgv
      rw [show a * (g x / g 0) + b * (g y / g 0) = (a * g x + b * g y) / g 0 by ring]
      exact div_le_div_of_nonneg_right hgv h0.le
    · intro x hx y hy hxy
      rw [hre _ hx, hre _ hy]
      exact div_le_div_of_nonneg_right (hanti hx hy hxy) h0.le
    · rw [hre 0 ⟨le_rfl, zero_le_one⟩, div_self h0.ne']
    · rw [hre 1 ⟨zero_le_one, le_rfl⟩]
      exact div_nonneg h1 h0.le
  have hr1 : (1 / 3 : ℝ) ≤ r 1 := by
    rw [hre 1 ⟨zero_le_one, le_rfl⟩, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h0]; linarith
  have hmix_r : MixBody (volume.prod (volume : Measure ℝ))
      (band (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) r (fun _ => 0)) := by
    have := segment_body.prob volume
    let p : ℝ → ℝ := fun x => (r x) ^ (Module.finrank ℝ ℝ)
    have hp_cont : Continuous p := hr.cont.pow _
    have hp_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x := fun x hx => pow_nonneg (hr.nn hx) _
    have hp_anti : AntitoneOn p (Icc (0 : ℝ) 1) := fun x hx y hy hxy =>
      pow_le_pow_left₀ (hr.nn hy) (hr.anti hx hy hxy) _
    have hp_pos : 0 < Strip.area p := by
      apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
        (fun x hx => hp_nn x (Ioc_subset_Icc_self hx))
      exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, hr.start]⟩
    have := MonotoneFiber.antitone_prob hp_cont hp_nn hp_pos
    have hmean_lo : 1 / ((Module.finrank ℝ ℝ : ℝ) + 2) ≤ Strip.mean p :=
      MonotoneFiber.width_pow_mean_lower hr (Module.finrank ℝ ℝ)
    have hmean_hi : Strip.mean p ≤ 1 / 2 :=
      MonotoneFiber.antitone_mean_le_half hp_cont hp_anti hp_pos
    have h1m : 1 ≤ ((3 : ℕ) : ℝ) * Strip.mean p := by
      simp only [Module.finrank_self, Nat.cast_one] at hmean_lo
      norm_num at hmean_lo ⊢; linarith
    have hband : ((Strip.law p).prod (uniform (volume : Measure ℝ) (Icc (-1 : ℝ) 1))).map
        (stretch r (fun _ => 0)) =
        uniform (volume.prod (volume : Measure ℝ))
          (band (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) r (fun _ => 0)) := by
      apply band_uniform volume volume isCompact_Icc segment_body.1 hr.cont continuous_const
        (fun x hx => hr.nn hx) (inv_nonneg.mpr hp_pos.le)
      rfl
    refine ⟨MonotoneFiber.Body.fiber_body segment_body (by norm_num) hr, (Strip.mean p, (0 : ℝ)), ?_⟩
    rw [← hband, Module.finrank_prod, Module.finrank_self]
    intro n w T hT hw hsum
    obtain ⟨ρ, hρ, hz, hm'⟩ :=
      WeightedAntitone.antitone_density_weighted hp_cont hp_nn hp_anti hp_pos (m := 3)
        (by decide) h1m w T hT hw (by simpa using hsum)
    have hz_box : ∀ᵐ z ∂ρ, ∀ i, z i ∈ Icc (0 : ℝ) 1 := by
      apply ae_all_iff.mpr; intro i
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hm' i]
      exact (Strip.law_inside p).mono fun _ h => Ioo_subset_Icc_self h
    rw [Prod.smul_mk]
    apply section_joint isCompact_Icc segment_body.1
      ((Strip.law_inside p).mono fun _ ht => Ioo_subset_Icc_self ht)
      (segment_body.support volume) segment_weighted hr.cont continuous_const
    refine ⟨ρ, hρ, ?_, hm'⟩
    filter_upwards [hz, hz_box] with z hz hz_box
    have hsum_z : ∑ i, w i * z i = (∑ i, w i) * Strip.mean p := by
      simpa only [level, mem_ofPred_eq, smul_eq_mul] using hz
    have hlin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - (2 / 3 : ℝ) * t ≤ r t := by
      have hcv := hr.conc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have heq : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp [smul_eq_mul]
      rw [heq, hr.start] at hcv
      simp only [smul_eq_mul, mul_one] at hcv
      nlinarith [hr1, ht.1]
    have h2T : 2 * T ≤ ∑ i, w i * r (z i) := by
      have h1' : ∑ i, w i * (1 - (2 / 3 : ℝ) * z i) ≤ ∑ i, w i * r (z i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlin (z i) (hz_box i)) (hw i).1
      have h2' : ∑ i, w i * (1 - (2 / 3 : ℝ) * z i) =
          (∑ i, w i) - (2 / 3 : ℝ) * (∑ i, w i * z i) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2', hsum_z] at h1'
      have hsum3 : ∑ i, w i = 3 * T := by simpa using hsum
      rw [hsum3] at h1'
      nlinarith [hmean_hi, hT]
    let T' : ℝ := (∑ i, w i * r (z i)) / 2
    have hT_le : T ≤ T' := by dsimp only [T']; linarith
    refine ⟨by simpa only [smul_eq_mul] using hsum_z, by simp, T', hT.trans_le hT_le, ?_, ?_⟩
    · intro i
      exact ⟨mul_nonneg (hw i).1 (hr.nn (hz_box i)),
        (mul_le_of_le_one_right (hw i).1 (hr.upper (hz_box i))).trans ((hw i).2.trans hT_le)⟩
    · simp only [T', Nat.cast_ofNat]; ring
  let Escale : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (MonotoneFiber.scaleE (g 0) h0)
  have hR : band (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) g (fun _ => 0) =
      Escale '' band (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) r (fun _ => 0) := by
    ext ⟨t, y⟩
    rw [MonotoneFiber.mem_band_zero]
    constructor
    · rintro ⟨ht, x, hx, rfl⟩
      refine ⟨(t, r t • x), MonotoneFiber.mem_band_zero.mpr ⟨ht, x, hx, rfl⟩, ?_⟩
      change (t, g 0 • (r t • x)) = (t, g t • x)
      rw [hre t ht, smul_smul, mul_div_cancel₀ _ h0.ne']
    · rintro ⟨⟨s, u⟩, hmem, hEq⟩
      obtain ⟨hs, x, hx, rfl⟩ := MonotoneFiber.mem_band_zero.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      refine ⟨hs, x, hx, ?_⟩
      change g s • x = g 0 • (r s • x)
      rw [hre s hs, smul_smul, mul_div_cancel₀ _ h0.ne']
  rw [hR]
  exact ((hmix_r.image (volume.prod volume) Escale).affine volume e z)

end PlanarMixUpgrades

end Wang.Symmetric
