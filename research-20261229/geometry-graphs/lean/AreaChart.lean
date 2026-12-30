import Ellipsoid
import EmpiricalCoupling

/-! The same pointwise Jacobian suffices for uniform marginals.  The
source domain may be any measurable set. The target is the original
Euclidean statement, in arbitrary real linear coordinates on ℂ. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Coordinates := ℂ ≃L[ℝ] Plane

def density (D : Set ℂ) (J : ℂ → ℝ≥0∞) : Measure ℂ :=
  (volume.restrict D).withDensity J

theorem change_chart {D : Set ℂ} (hD : MeasurableSet D) {F : ℂ → ℂ}
    (hm : Measurable F) (hi : InjOn F D)
    (L : ℂ → ℂ →L[ℝ] ℂ) (hd : ∀ z ∈ D, HasFDerivAt F (L z) z)
    {J : ℂ → ℝ≥0∞} (hj : ∀ z ∈ D, ENNReal.ofReal |(L z).det| = J z) :
    (density D J).map F = (volume : Measure ℂ).restrict (F '' D) := by
  ext S hS
  have ht := (hm hS).inter hD
  have ht' : F '' (F ⁻¹' S ∩ D) = S ∩ F '' D := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hxD⟩,rfl⟩
      exact ⟨hx,x,hxD,rfl⟩
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
  rw [Measure.map_apply hm hS, Measure.restrict_apply hS, ← ht', density,
    withDensity_apply _ (hm hS), Measure.restrict_restrict (hm hS)]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume ht
      (fun z hz => (hd z hz.2).hasFDerivWithinAt) (hi.mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with z hz
  exact (hj z hz.2).symm

theorem image_scalar (e : Coordinates) (K : Set ℂ) (hK : MeasurableSet (e '' K)) :
    ∃ a : ℝ≥0∞, ((volume : Measure ℂ).restrict K).map e =
        a • volume.restrict (e '' K) := by
  have hp : Filter.Tendsto e (Filter.cocompact ℂ) (Filter.cocompact Plane) := by
    intro s hs
    obtain ⟨B,hB,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' B,hB.image e.symm.continuous,?_⟩
    intro z hz
    apply hsub
    intro hz'
    exact hz ⟨e z,hz',e.symm_apply_apply z⟩
  haveI : ((volume : Measure ℂ).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let a : ℝ≥0∞ := ↑(((volume : Measure ℂ).map e).addHaarScalarFactor volume)
  have he : (volume : Measure ℂ).map e = a • volume :=
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℂ).map e) volume
  refine ⟨a,?_⟩
  rw [← Measure.restrict_smul, ← he, Measure.restrict_map e.continuous.measurable hK,
    Set.preimage_image_eq _ e.injective]

theorem common {n : ℕ} (hn : 0 < n) (e : Coordinates) {K : Set ℂ}
    (hK : IsConvexBody (e '' K))
    (F : Fin n → ℂ → ℂ) (hm : ∀ i, Measurable (F i))
    (hs : ∀ z, ∑ i, F i z = 0)
    (μ : Measure ℂ) (hμ : ∀ i, μ.map (F i) = (volume : Measure ℂ).restrict K) :
    CompletelyMixable n (uniformOn (e '' K)) := by
  obtain ⟨a,ha⟩ := image_scalar e K hK.1.measurableSet
  let Φ : ℂ → Fin n → Plane := fun z i => e (F i z)
  have hΦ : Measurable Φ := measurable_pi_lambda _ fun i => e.continuous.measurable.comp (hm i)
  let ρ := μ.map Φ
  have hρ (i : Fin n) : ρ.map (fun x => x i) = a • volume.restrict (e '' K) := by
    rw [show ρ = μ.map Φ by rfl, Measure.map_map (measurable_pi_apply i) hΦ]
    change μ.map (e ∘ F i) = _
    rw [← Measure.map_map e.continuous.measurable (hm i),hμ,ha]
  have hz : volume (e '' K) ≠ 0 :=
    ne_of_gt ((isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset))
  have ha0 : a ≠ 0 := by
    intro he
    have hh := congrArg (fun ν : Measure Plane => ν Set.univ) ha
    simp only [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,he,zero_smul,Measure.coe_zero,
      Pi.zero_apply] at hh
    have hO : (e ⁻¹' interior (e '' K)).Nonempty :=
      hK.2.2.preimage e.surjective
    have hpos := (isOpen_interior.preimage e.continuous).measure_pos volume hO
    have hsub : e ⁻¹' interior (e '' K) ⊆ K := by
      simpa only [Set.preimage_image_eq _ e.injective] using
        Set.preimage_mono (f := e) (interior_subset (s := e '' K))
    exact (ne_of_gt (hpos.trans_le (measure_mono hsub))) hh
  have hat : a ≠ ⊤ := by
    intro he
    have hh := congrArg (fun ν : Measure Plane => ν Set.univ) ha
    simp only [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,
      he, ENNReal.top_mul hz] at hh
    have hc : IsCompact K := by
      have hx : e.symm '' (e '' K) = K := by simp [Set.image_image]
      rw [← hx]
      exact hK.1.image e.symm.continuous
    exact hc.measure_lt_top.ne hh
  let γ := (volume (e '' K))⁻¹ • a⁻¹ • ρ
  have hγ (i : Fin n) : γ.map (fun x => x i) = uniformOn (e '' K) := by
    unfold γ
    rw [Measure.map_smul,Measure.map_smul,hρ,smul_smul a⁻¹ a,
      ENNReal.inv_mul_cancel ha0 hat,one_smul]
    rfl
  refine ⟨γ,?_,hγ,0,?_⟩
  · constructor
    have he := congrArg (fun ν : Measure Plane => ν Set.univ) (hγ ⟨0,hn⟩)
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,Set.preimage_univ,
        (uniformOn_probability hK).measure_univ] at he
    exact he
  · have hsρ : ∀ᵐ x ∂ρ, ∑ i, x i = 0 := by
      rw [show ρ = μ.map Φ by rfl, ae_map_iff hΦ.aemeasurable
        (measurableSet_eq_fun (by fun_prop) measurable_const)]
      exact Filter.Eventually.of_forall fun z => by
        change ∑ i, e (F i z) = 0
        rw [← map_sum,hs,map_zero]
    rw [ae_iff] at hsρ ⊢
    simp only [γ,Measure.smul_apply,smul_eq_mul,hsρ,mul_zero]

#print axioms change_chart
#print axioms common
end AreaChart
