import EvenLaws

/-! Requiring all zero-offset observations and the energy still
does not identify a general density on a convex body. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.SignTest

theorem sign_bound {d n : ℕ} {μ : Measure (V d)}
    (hi : Integrable (fun x => x) μ) (hz : (∫ x, x ∂μ) = 0)
    (hn : 0 < n) (hm : CompletelyMixable n μ) (L : V d →L[ℝ] ℝ) :
    1 ≤ (n:ℝ)*μ.real {x | L x ≤ 0} := by
  obtain ⟨π,hπ,hp,b,hs⟩ := hm
  have he := forced_sum hi hp hs
  rw [hz,smul_zero] at he
  have hh : ∀ᵐ x ∂π, ∃ i, L (x i) ≤ 0 := by
    filter_upwards [hs] with x hx
    by_contra! h
    have hp : 0 < ∑ i, L (x i) :=
      Finset.sum_pos (fun i _ => h i) (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
    rw [← map_sum,hx,he,map_zero] at hp
    exact hp.false
  let B : Set (V d) := {x | L x ≤ 0}
  let S (i : Fin n) := (fun x : Fin n → V d => x i) ⁻¹' B
  have hb : MeasurableSet B := (isClosed_le L.continuous continuous_const).measurableSet
  have hs' : π.real (⋃ i, S i) = 1 := by
    have h : (⋃ i, S i) =ᵐ[π] univ :=
      hh.mono fun _ hx => propext (iff_of_true (mem_iUnion.mpr hx) trivial)
    rw [Measure.real,measure_congr h,← Measure.real,probReal_univ]
  have ht (i) : π.real (S i) = μ.real B := by
    rw [← hp i,Measure.real,Measure.real,Measure.map_apply (measurable_pi_apply i) hb]
  have h := measureReal_iUnion_fintype_le (μ := π) S
  rw [hs'] at h
  simpa only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

lemma alt_center (e : Base ≃L[ℝ] V 2) :
    Integrable (fun x => x) (alt.map e) ∧ (∫ x, x ∂alt.map e) = 0 := by
  have := tilt_prob
  exact map_mean e (segment_int.of_measure_le_smul ENNReal.ofReal_ne_top tilt_le) tilt_mean

lemma square_center (e : Base ≃L[ℝ] V 2) : center (e '' box) = 0 := by
  have := segment_body.prob volume
  rw [center,← map_reference e]
  exact (map_mean e segment_int segment_mean).2

def axis (e : Base ≃L[ℝ] V 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.symm.toContinuousLinearMap

lemma axis_mass (e : Base ≃L[ℝ] V 2) : (alt.map e).real {x | axis e x ≤ 0} = 5/16 := by
  have := segment_body.prob volume
  have hb : MeasurableSet {x | axis e x ≤ 0} :=
    (isClosed_le (axis e).continuous continuous_const).measurableSet
  have he : e ⁻¹' {x | axis e x ≤ 0} = Prod.fst ⁻¹' (Iic (0:ℝ)) := by
    ext p
    change (e.symm (e p)).1 ≤ 0 ↔ p.1 ≤ 0
    rw [e.symm_apply_apply]
  rw [Measure.real,Measure.map_apply e.continuous.measurable hb,he,
    ← Measure.map_apply measurable_fst measurableSet_Iic,alt,Measure.map_fst_prod,
    measure_univ,one_smul]
  exact tilt_mass

theorem no_three (e : Base ≃L[ℝ] V 2) : ¬ CompletelyMixable 3 (alt.map e) := by
  intro h
  have ht := sign_bound (alt_center e).1 (alt_center e).2 (by decide : 0 < 3) h (axis e)
  rw [axis_mass] at ht
  norm_num at ht

theorem passes_centered (e : Base ≃L[ℝ] V 2) (n : ℕ) (hn : 2 ≤ n)
    (I : Type) [Fintype I] (L : I → Width.Ax 2) :
    let f := fun x : V 2 => (∑ j, |L j x|) - ‖x‖^2
    ∃ x : Fin n → V 2, (∀ i, x i ∈ e '' box) ∧
      (∑ i, x i) = n • ∫ z, z ∂alt.map e ∧
      (∑ i, f (x i)) ≤ (n:ℝ) * ∫ z, f z ∂alt.map e := by
  let q (i) : Width.Cut 2 := (L i,0)
  let f := fun x : V 2 => (∑ j, |L j x|) - ‖x‖^2
  have hf : Continuous f := by unfold f; fun_prop
  have he (x) : Width.score q x = f x := by simp [Width.score,Width.width,Width.energy,q,f]
  have hm := even_image e f hf.measurable (fun x => by simp [f])
  have ht := congrArg (fun ρ => ∫ y, y ∂ρ) hm
  have hi : Continuous (fun y : ℝ => y) := continuous_id
  change (∫ y, y ∂(alt.map e).map f) = ∫ y, y ∂(uniformOn (e '' box)).map f at ht
  rw [integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable] at ht
  obtain ⟨x,⟨hx,hx'⟩,hb⟩ := Width.exact_test (square_mixes e).1
    ((square_mixes e).2 n hn) I q
  rw [square_center] at hx'
  simp only [he,← ht] at hb
  exact ⟨x,hx,by rw [(alt_center e).2]; exact hx',hb⟩

/-- With the negative quadratic deleted even arbitrary offsets
become vacuous, witnessed simultaneously by the constant tuple. -/
theorem unpenalized {d : ℕ} {K : Set (V d)} (hc : IsCompact K)
    {μ : Measure (V d)} [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, x ∈ K)
    (hc' : (∫ x, x ∂μ) ∈ K) (n : ℕ) :
    ∃ x : Fin n → V d, (∀ i, x i ∈ K) ∧
      (∑ i, x i) = n • (∫ z, z ∂μ) ∧
      ∀ (I : Type) [Fintype I] (q : I → Width.Cut d),
        (∑ i, ∑ j, Width.width (q j) (x i)) ≤
          (n:ℝ) * ∫ z, ∑ j, Width.width (q j) z ∂μ := by
  let c := ∫ z, z ∂μ
  refine ⟨fun _ => c,fun _ => hc',by simp [c],fun I _ q => ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_finsetSum _ (fun j _ => int_on_support hc hm (Width.width_cont (q j)))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  refine Finset.sum_le_sum fun j _ => ?_
  let L := (q j).1
  let t := (q j).2
  have hid := int_on_support hc hm (show Continuous (fun z : V d => z) from continuous_id)
  have he : L c - t = ∫ z, L z - t ∂μ := by
    rw [integral_sub (L.integrable_comp hid) (integrable_const _),L.integral_comp_comm hid,
      integral_const,probReal_univ,one_smul]
  change |L c-t| ≤ ∫ z, |L z-t| ∂μ
  rw [he,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm (fun z => L z - t)

theorem alt_unpenalized (e : Base ≃L[ℝ] V 2) :
    ∃ x : Fin 3 → V 2, (∀ i, x i ∈ e '' box) ∧
      (∑ i, x i) = 3 • (∫ z, z ∂alt.map e) ∧
      ∀ (I : Type) [Fintype I] (q : I → Width.Cut 2),
        (∑ i, ∑ j, Width.width (q j) (x i)) ≤
          (3:ℝ) * ∫ z, ∑ j, Width.width (q j) z ∂alt.map e := by
  have := alt_prob
  have := Measure.isProbabilityMeasure_map (μ := alt) e.continuous.measurable.aemeasurable
  have hk := (square_mixes e).1
  have hh : alt.map e ≪ uniformOn (e '' box) :=
    (Measure.absolutelyContinuous_of_le (tilted_bounds e).2).trans Measure.smul_absolutelyContinuous
  have hm := (uniformOn_ae hk.1).filter_mono hh.ae_le
  have hu := unpenalized hk.1 hm
    (hk.2.1.integral_mem hk.1.isClosed hm (alt_center e).1) 3
  simpa only [Nat.cast_ofNat] using hu

/-- These are different laws on the same geometric body. Only the
uniform one is an instance of Wang's problem. -/
theorem even_data_countertest (e : Base ≃L[ℝ] V 2) :
    let K := e '' box
    IsConvexBody K ∧ center K = 0 ∧ (∀ n, 2 ≤ n → Exact n K) ∧
    ∃ ν : Measure (V 2), IsProbabilityMeasure ν ∧
      (∫ x, x ∂ν) = 0 ∧ ENNReal.ofReal (1/16) • uniformOn K ≤ ν ∧
      ν ≤ ENNReal.ofReal (31/16) • uniformOn K ∧
      (∀ (Y : Type) [MeasurableSpace Y] (f : V 2 → Y), Measurable f →
        (∀ x, f (-x) = f x) → ν.map f = (uniformOn K).map f) ∧
      ν.real {x | axis e x ≤ 0} = 5/16 ∧ ¬ CompletelyMixable 3 ν := by
  have := alt_prob
  exact ⟨(square_mixes e).1,square_center e,(square_mixes e).2,alt.map e,
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable,
    (alt_center e).2,(tilted_bounds e).1,(tilted_bounds e).2,fun _ _ => even_image e,
    axis_mass e,no_three e⟩

end Wang.SignTest
