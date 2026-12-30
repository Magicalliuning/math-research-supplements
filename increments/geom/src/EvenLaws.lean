import TiltMass
import FiniteWidths
import MonotonePlane

/-! Exact agreement on every even measurable observation on a
parallelogram. The probability laws themselves need not agree. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.SignTest

lemma reflected_tilt :
    tilt + tilt.map Neg.neg = segmentLaw + segmentLaw := by
  have := tilt_prob
  have := segment_body.prob volume
  have := Measure.isProbabilityMeasure_map (μ := tilt) measurable_neg.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_add_measure (f.integrable _) (f.integrable _),
    integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable,← two_mul]
  exact sum_tilt (f.integrable _)

abbrev Base := ℝ × ℝ
def box := unitSegment ×ˢ unitSegment
def alt := tilt.prod segmentLaw
def reference := segmentLaw.prod segmentLaw

lemma reflected_alt : alt + alt.map Neg.neg = reference + reference := by
  have := tilt_prob
  have := segment_body.prob volume
  have := Measure.isProbabilityMeasure_map (μ := tilt) measurable_neg.aemeasurable
  have he : alt.map Neg.neg = (tilt.map Neg.neg).prod segmentLaw := by
    have h := Measure.map_prod_map tilt segmentLaw measurable_neg measurable_neg
    rw [neg_segment.map_eq] at h
    exact h.symm
  rw [he,alt,reference,← Measure.add_prod,reflected_tilt,Measure.add_prod]

lemma alt_bounds :
    ENNReal.ofReal (1/16) • reference ≤ alt ∧
      alt ≤ ENNReal.ofReal (31/16) • reference := by
  have := segment_body.prob volume
  rw [alt,reference,← Measure.prod_smul_left,← Measure.prod_smul_left]
  exact ⟨Measure.prod_mono le_tilt le_rfl,Measure.prod_mono tilt_le le_rfl⟩

lemma alt_prob : IsProbabilityMeasure alt := by
  have := tilt_prob
  have := segment_body.prob volume
  exact inferInstanceAs (IsProbabilityMeasure (tilt.prod segmentLaw))

lemma even_obs {E Y : Type} [MeasurableSpace E] [Neg E] [MeasurableNeg E]
    [MeasurableSpace Y] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ + μ.map Neg.neg = ν + ν)
    (f : E → Y) (hf : Measurable f) (he : ∀ x, f (-x) = f x) : μ.map f = ν.map f := by
  have := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) hf.aemeasurable
  have hh := congrArg (fun ρ => Measure.map f ρ) h
  change (μ + μ.map Neg.neg).map f = (ν + ν).map f at hh
  rw [Measure.map_add _ _ hf,Measure.map_add _ _ hf,Measure.map_map hf measurable_neg,
    show f ∘ Neg.neg = f from funext he] at hh
  ext S _
  have hs := congrArg (fun ρ : Measure Y => ρ.real S) hh
  change (μ.map f + μ.map f).real S = (ν.map f + ν.map f).real S at hs
  rw [measureReal_add_apply,measureReal_add_apply] at hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map f).real S = (ν.map f).real S
  linarith

lemma prod_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun t => t) μ) (he : (∫ t, t ∂μ) = 0) :
    Integrable (fun p => p) (μ.prod segmentLaw) ∧ (∫ p, p ∂μ.prod segmentLaw) = 0 := by
  have := segment_body.prob volume
  have hf : Integrable Prod.fst (μ.prod segmentLaw) := by
    have hh : Integrable (fun t => t) ((μ.prod segmentLaw).map Prod.fst) := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
      exact hi
    exact hh.comp_measurable measurable_fst
  have hs : Integrable Prod.snd (μ.prod segmentLaw) := by
    have hh : Integrable (fun t => t) ((μ.prod segmentLaw).map Prod.snd) := by
      rw [Measure.map_snd_prod,measure_univ,one_smul]
      exact segment_int
    exact hh.comp_measurable measurable_snd
  have h : Integrable (fun p => p) (μ.prod segmentLaw) := hf.prodMk hs
  refine ⟨h,Prod.ext ?_ ?_⟩
  · have ht := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm h
    change (∫ z, z.1 ∂μ.prod segmentLaw) = (∫ z, z ∂μ.prod segmentLaw).1 at ht
    rw [← ht,integral_fun_fst (fun x => x),he,smul_zero,Prod.fst_zero]
  · have ht := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm h
    change (∫ z, z.2 ∂μ.prod segmentLaw) = (∫ z, z ∂μ.prod segmentLaw).2 at ht
    rw [← ht,integral_fun_snd (fun x => x),segment_mean,smul_zero,Prod.snd_zero]

variable (e : Base ≃L[ℝ] V 2)

lemma square_mixes : IsConvexBody (e '' box) ∧
    (∀ n, 2 ≤ n → Exact n (e '' box)) := by
  have hp := segment_body.prob volume
  have hb := segment_body.prod segment_body
  have h := hb.image e
  refine ⟨h,fun n hn => ?_⟩
  have hw : Weighted (reference.map e) 2 (e (0,0)) :=
    Weighted.linear (Weighted.prod segment_weighted segment_weighted) e.toContinuousLinearMap
  have hr : reference.map e = uniformOn (e '' box) := by
    rw [reference,uniform_prod segment_body segment_body volume volume,
      uniform_image hb (volume.prod volume) volume e]
    rfl
  rw [hr] at hw
  exact exact_of_weighted h hw (by decide) hn

lemma map_reference : reference.map e = uniformOn (e '' box) := by
  rw [reference,uniform_prod segment_body segment_body volume volume,
    uniform_image (segment_body.prod segment_body) (volume.prod volume) volume e]
  rfl

lemma tilted_bounds :
    ENNReal.ofReal (1/16) • uniformOn (e '' box) ≤ alt.map e ∧
      alt.map e ≤ ENNReal.ofReal (31/16) • uniformOn (e '' box) := by
  rw [← map_reference e,← Measure.map_smul,← Measure.map_smul]
  exact ⟨Measure.map_mono alt_bounds.1 e.continuous.measurable,
    Measure.map_mono alt_bounds.2 e.continuous.measurable⟩

lemma even_image {Y : Type} [MeasurableSpace Y] (f : V 2 → Y)
    (hf : Measurable f) (he : ∀ x, f (-x) = f x) :
    (alt.map e).map f = (uniformOn (e '' box)).map f := by
  have := alt_prob
  have := segment_body.prob volume
  have : IsProbabilityMeasure reference := by unfold reference; infer_instance
  rw [← map_reference e,Measure.map_map hf e.continuous.measurable,
    Measure.map_map hf e.continuous.measurable]
  exact even_obs reflected_alt _ (hf.comp e.continuous.measurable)
    (fun x => by simp [he])

lemma map_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun t => t) μ) (he : (∫ t, t ∂μ) = 0) :
    Integrable (fun p => p) ((μ.prod segmentLaw).map e) ∧
      (∫ p, p ∂(μ.prod segmentLaw).map e) = 0 := by
  have hh := prod_mean hi he
  constructor
  · exact (integrable_map_measure continuous_id.aestronglyMeasurable
      e.continuous.measurable.aemeasurable).mpr (e.toContinuousLinearMap.integrable_comp hh.1)
  · rw [integral_map e.continuous.measurable.aemeasurable
      (show Continuous (fun x : V 2 => x) from continuous_id).aestronglyMeasurable]
    exact (e.toContinuousLinearMap.integral_comp_comm hh.1).trans
      (by rw [hh.2,map_zero])

end Wang.SignTest
