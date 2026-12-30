import CriticalLift
import OrthogonalArrays

/-!
A direct special case of the statement on main. We transport a uniform ball
through a finite family of explicit orthogonal maps, and then through any
invertible affine change of variables. All dimensions use the same proof.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set
open scoped ENNReal

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem uniformOn_probability {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have h₀ : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
      (measure_mono interior_subset))
  have h₁ : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  constructor
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ h₁]

private theorem affine_volume {d : ℕ} (e : V d ≃L[ℝ] V d) (b : V d) :
    ∃ a : ℝ≥0∞, (volume : Measure (V d)).map (fun x => e x + b) = a • volume := by
  have hp : Filter.Tendsto e (Filter.cocompact (V d)) (Filter.cocompact (V d)) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
    intro x hx
    apply hsub
    intro he
    exact hx ⟨e x, he, e.symm_apply_apply x⟩
  let hHaar : ((volume : Measure (V d)).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let a : ℝ≥0∞ := ↑(((volume : Measure (V d)).map e).addHaarScalarFactor volume)
  have hl : (volume : Measure (V d)).map e = a • volume :=
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure (V d)).map e) volume
  have ht := measurePreserving_add_right (volume : Measure (V d)) b
  refine ⟨a, ?_⟩
  change Measure.map ((fun y : V d => y+b) ∘ e) volume = _
  rw [← Measure.map_map ht.measurable e.continuous.measurable, hl, Measure.map_smul, ht.map_eq]

theorem uniformOn_affine_image {d : ℕ} {K : Set (V d)}
    (hc : IsCompact K) (hu : IsProbabilityMeasure (uniformOn K))
    (e : V d ≃L[ℝ] V d) (b : V d) :
    (uniformOn K).map (fun x => e x + b) =
        uniformOn ((fun x => e x + b) '' K) := by
  let f : V d → V d := fun x => e x + b
  have hf : Continuous f := e.continuous.add continuous_const
  have hi : Function.Injective f := fun x y h => e.injective (add_right_cancel h)
  let L := f '' K
  have hm : MeasurableSet L := (hc.image hf).measurableSet
  obtain ⟨a, ha⟩ := affine_volume e b
  have hu' : IsProbabilityMeasure ((uniformOn K).map f) :=
    Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  have he : (volume.restrict K).map f = (volume.map f).restrict L := by
    rw [Measure.restrict_map hf.measurable hm]
    simp only [L, Set.preimage_image_eq _ hi]
  have hprop : ∃ s : ℝ≥0∞, (uniformOn K).map f = s • volume.restrict L := by
    change (volume : Measure (V d)).map f = _ at ha
    rw [uniformOn, Measure.map_smul, he, ha, Measure.restrict_smul, smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hprop
  have h1 := hu'.measure_univ
  rw [hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h1
  change (uniformOn K).map f = uniformOn L
  rw [hs, ENNReal.eq_inv_of_mul_eq_one_left h1]
  rfl

theorem mix_affine_image {d n : ℕ} {ν : Measure (V d)} (h : CompletelyMixable n ν)
    (e : V d ≃L[ℝ] V d) (b : V d) :
    CompletelyMixable n (ν.map (fun x => e x + b)) := by
  obtain ⟨μ, hp, hm, s, hs⟩ := h
  let f : V d → V d := fun x => e x + b
  let A : (Fin n → V d) → (Fin n → V d) := fun x i => f (x i)
  have hf : Measurable f := (e.continuous.add continuous_const).measurable
  have ha : Measurable A := measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  refine ⟨μ.map A, Measure.isProbabilityMeasure_map ha.aemeasurable, ?_, e s + n • b, ?_⟩
  · intro i
    change Measure.map (fun x => x i) (μ.map A) = ν.map f
    rw [Measure.map_map (measurable_pi_apply i) ha, ← hm i,
      Measure.map_map hf (measurable_pi_apply i)]
    rfl
  · rw [ae_map_iff ha.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [hs] with x hx
    change ∑ i, (e (x i) + b) = _
    rw [Finset.sum_add_distrib, ← map_sum, hx, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]

private theorem orthogonal_equivs {d n : ℕ} (h : BalancedOrthogonal d n) :
    ∃ e : Fin n → (V d ≃L[ℝ] V d),
      (∀ i x, ‖e i x‖ = ‖x‖) ∧ ∀ x, ∑ i, e i x = 0 := by
  obtain ⟨f, fa, fs, fnorm, fsum⟩ := h
  let A (i : Fin n) : V d →ₗ[ℝ] V d :=
    { toFun := fun x => WithLp.toLp 2 (f i (WithLp.ofLp x))
      map_add' := by
        intro x y
        ext j
        change (f i (WithLp.ofLp x + WithLp.ofLp y)) j =
          f i (WithLp.ofLp x) j + f i (WithLp.ofLp y) j
        rw [fa]
        rfl
      map_smul' := by
        intro r x
        ext j
        change f i (r • WithLp.ofLp x) j = r • f i (WithLp.ofLp x) j
        rw [fs]
        rfl }
  have hn (i : Fin n) (x : V d) : ‖A i x‖ = ‖x‖ := by
    have he : ‖A i x‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact fnorm i (WithLp.ofLp x)
    nlinarith [norm_nonneg (A i x), norm_nonneg x]
  have hi (i : Fin n) : Function.Injective (A i) := by
    apply (LinearMap.ker_eq_bot).mp
    apply (LinearMap.ker_eq_bot').mpr
    intro x hx
    have hh := hn i x
    rw [hx, norm_zero] at hh
    exact norm_eq_zero.mp hh.symm
  let e (i : Fin n) : V d ≃L[ℝ] V d :=
    (LinearEquiv.ofBijective (A i) ⟨hi i, (LinearMap.injective_iff_surjective).mp (hi i)⟩
      ).toContinuousLinearEquiv
  refine ⟨e, hn, ?_⟩
  intro x
  ext j
  change (EuclideanSpace.proj j : V d →L[ℝ] ℝ) (∑ i, e i x) = 0
  rw [map_sum]
  exact fsum (WithLp.ofLp x) j

theorem mix_closedBall_of_array {d n : ℕ} {r : ℝ} (hr : 0 < r)
    (h : BalancedOrthogonal d n) :
    CompletelyMixable n (uniformOn (Metric.closedBall (0 : V d) r)) := by
  let K := Metric.closedBall (0 : V d) r
  have hK : IsConvexBody K := by
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  have hu := uniformOn_probability hK
  obtain ⟨e, he, hs⟩ := orthogonal_equivs h
  let A : V d → (Fin n → V d) := fun x i => e i x
  have ha : Measurable A :=
    measurable_pi_lambda _ fun i => (e i).continuous.measurable
  refine ⟨(uniformOn K).map A, Measure.isProbabilityMeasure_map ha.aemeasurable, ?_, 0, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) ha]
    have hi : (e i) '' K = K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [K, Metric.mem_closedBall, dist_zero_right, he] using hy
      · intro hx
        obtain ⟨y, rfl⟩ := (e i).surjective x
        exact ⟨y, by simpa only [K, Metric.mem_closedBall, dist_zero_right, he] using hx, rfl⟩
    have hm := uniformOn_affine_image hK.1 hu (e i) 0
    simp only [add_zero, hi] at hm
    exact hm
  · rw [ae_map_iff ha.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact Filter.Eventually.of_forall hs

/-- The statement on main for every nondegenerate affine image of a closed ball. -/
theorem ellipsoid_threshold {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n)
    {r : ℝ} (hr : 0 < r) (e : V d ≃L[ℝ] V d) (b : V d) :
    CompletelyMixable n (uniformOn ((fun x => e x + b) '' Metric.closedBall 0 r)) := by
  have hK : IsConvexBody (Metric.closedBall (0 : V d) r) := by
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  rw [← uniformOn_affine_image hK.1 (uniformOn_probability hK) e b]
  exact mix_affine_image (mix_closedBall_of_array hr (BalancedOrthogonal.threshold hd hn)) e b

#print axioms ellipsoid_threshold

end OMA.S_finance_convex_body_complete_mixability
