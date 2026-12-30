import FiniteSupport

/-! A compact limit argument. The sampled points used for duality
may move with the support function. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

variable {P : Plane → ℝ} {B : Set Plane} {F : ℕ → Fan}

lemma Support.body (h : Support P) : Body (unit P) := by
  obtain ⟨B,F,hB,hsub,_⟩ := h.approx
  have hc := isClosed_le (h.cont.add (h.cont.comp continuous_neg)) (continuous_const (y := 2))
  exact ⟨hB.of_isClosed_subset hc ((hsub 0).1.trans (hsub 0).2),
    h.convex,0,h.open_zero⟩

lemma integral_approximants (h : Support P) (hB : IsCompact B)
    (hs : ∀ n, unit P ⊆ (F n).region ∧ (F n).region ⊆ B)
    (ht : ∀ x, Tendsto (fun n => (F n).p x) atTop (𝓝 (P x)))
    (f : Plane → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x in (F n).region, f x) atTop (𝓝 (∫ x in unit P, f x)) := by
  have he (x : Plane) : ∀ᶠ n in atTop, x ∈ (F n).region ↔ x ∈ unit P := by
    by_cases hx : x ∈ unit P
    · exact Eventually.of_forall fun n => iff_of_true ((hs n).1 hx) hx
    have hl : 2 < P x + P (-x) := lt_of_not_ge hx
    filter_upwards [((ht x).add (ht (-x))).eventually_const_lt hl] with n hn
    exact iff_of_false (not_le.mpr hn) hx
  have hi : Integrable (B.indicator fun x => ‖f x‖) :=
    (hf.norm.continuousOn.integrableOn_compact hB).integrable_indicator hB.measurableSet
  have hm (n) : AEStronglyMeasurable ((F n).region.indicator f) volume :=
    (hf.measurable.indicator (F n).region_closed.measurableSet).aestronglyMeasurable
  have hh (n) : ∀ᵐ x ∂volume, ‖(F n).region.indicator f x‖ ≤
      B.indicator (fun x => ‖f x‖) x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ (F n).region
    · rw [indicator_of_mem hx,indicator_of_mem ((hs n).2 hx)]
    rw [indicator_of_notMem hx,norm_zero]
    exact indicator_nonneg (fun x _ => norm_nonneg (f x)) x
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n => (F n).region.indicator f x) atTop
      (𝓝 ((unit P).indicator f x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with n hn
    by_cases hx : x ∈ unit P
    · rw [indicator_of_mem hx,indicator_of_mem (hn.mpr hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (hn.not.mpr hx)]
  have hh' := tendsto_integral_of_dominated_convergence _ hm hi hh hl
  simpa only [integral_indicator (h.body.1.measurableSet),
    integral_indicator (Fan.region_closed _).measurableSet] using hh'

lemma uniform_approximants (h : Support P) (hB : IsCompact B)
    (hs : ∀ n, unit P ⊆ (F n).region ∧ (F n).region ⊆ B)
    (ht : ∀ x, Tendsto (fun n => (F n).p x) atTop (𝓝 (P x)))
    (f : Plane → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂uniform volume (F n).region) atTop
      (𝓝 (∫ x, f x ∂uniform volume (unit P))) := by
  have hv : Tendsto (fun n => (volume (F n).region).toReal) atTop
      (𝓝 (volume (unit P)).toReal) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def] using
      integral_approximants h hB hs ht (fun _ => 1) continuous_const
  have hp : 0 < volume (unit P) := (isOpen_interior.measure_pos volume h.body.2.2).trans_le
    (measure_mono interior_subset)
  have hn := (ENNReal.toReal_pos hp.ne' h.body.1.measure_lt_top.ne).ne'
  simpa only [uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] using
    (hv.inv₀ hn).mul (integral_approximants h hB hs ht f hf)

theorem Support.perimeter (h : Support P) :
    Joint (Balanced P) (fun _ => uniform volume (unit P)) := by
  obtain ⟨B,F,hB,hs,ht,hc⟩ := h.approx
  have hk (n) : IsCompact (F n).region :=
    hB.of_isClosed_subset (F n).region_closed (hs n).2
  have := h.body.prob volume
  let C := {x : Fin 3 → Plane | ∀ i, x i ∈ B} ∩ Balanced P
  have hC : IsCompact C := (isCompact_pi_infinite (fun _ => hB)).inter_right
    (balanced_closed h.cont)
  suffices hh : Joint C (fun _ => uniform volume (unit P)) by
    obtain ⟨π,hπ,ha,hm⟩ := hh
    exact ⟨π,hπ,ha.mono fun _ hx => hx.2,hm⟩
  apply JointMoment.joint hC
  intro f
  have hex (n : ℕ) : ∃ x : Fin 3 → Plane, (∀ i, x i ∈ B) ∧ x ∈ Balanced (F n).p ∧
      ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂uniform volume (F n).region := by
    obtain ⟨π,hπ,ha,hm⟩ := Fan.polygon_perimeter (hk n)
    have hx (i : Fin 3) : ∀ᵐ x ∂π, x i ∈ B := by
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hm]
      exact ((Fan.region_body (hk n)).support volume).mono fun _ hy => (hs n).2 hy
    have hj : Joint ({x : Fin 3 → Plane | ∀ i, x i ∈ B} ∩ Balanced (F n).p)
        (fun _ => uniform volume (F n).region) := ⟨π,hπ,(ae_all_iff.mpr hx).and ha,hm⟩
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := hj.test f
    exact ⟨z,hz,hz',he⟩
  choose x hx hb he using hex
  obtain ⟨y,hy,φ,hφ,hl⟩ := (isCompact_pi_infinite (fun _ : Fin 3 => hB)).isSeqCompact
    (x := x) hx
  have hlim (i : Fin 3) : Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hl
  have ha : Tendsto (fun n => ∑ i, x (φ n) i) atTop (𝓝 (∑ i, y i)) :=
    tendsto_finsetSum _ (fun i _ => hlim i)
  have hp : Tendsto (fun n => ∑ i, (F (φ n)).p (x (φ n) i)) atTop (𝓝 (∑ i, P (y i))) :=
    tendsto_finsetSum _ (fun i _ => hc φ hφ.tendsto_atTop _ _ (hlim i))
  refine ⟨y,⟨hy,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique ha (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hb (φ n)).1.symm))
  · exact tendsto_nhds_unique hp (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hb (φ n)).2.symm))
  · exact le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ fun i _ => ((f i).continuous.tendsto _).comp (hlim i))
      (tendsto_finsetSum _ fun i _ =>
        (uniform_approximants h hB hs ht (f i) (f i).continuous).comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => he (φ n))

end Wang.Perimeter
