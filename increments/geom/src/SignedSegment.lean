import Rectangles

/-! An asymmetric tilt and its even part. The relative density is
between 1/16 and 31/16, the mean is zero, and the positive half
carries 11/16. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Wang.SignTest

def weight (t : ℝ) : ℝ :=
  if t = 0 then 1 else if 0 < t then
    (if t ≤ 2/3 then 31/16 else 4/16)
  else if -t ≤ 2/3 then 1/16 else 28/16

lemma weight_meas : Measurable weight := by
  unfold weight
  apply Measurable.ite measurableSet_eq measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_le measurable_id.neg measurable_const)
      measurable_const measurable_const)

lemma weight_bounds (t : ℝ) : weight t ∈ Icc (1/16:ℝ) (31/16) := by
  unfold weight
  split_ifs <;> norm_num

lemma weight_nn (t : ℝ) : 0 ≤ weight t := le_trans (by norm_num) (weight_bounds t).1

lemma weight_pair (t : ℝ) : weight t + weight (-t) = 2 := by
  rcases lt_trichotomy t 0 with h|h|h
  · simp only [weight,if_neg h.ne,if_neg (not_lt.mpr h.le),if_neg (neg_pos.mpr h).ne',
      if_pos (neg_pos.mpr h)]
    split <;> norm_num
  · simp [h,weight]; norm_num
  · simp only [weight,if_neg h.ne',if_pos h,if_neg (neg_neg_of_pos h).ne,
      if_neg (not_lt.mpr (neg_neg_of_pos h).le),neg_neg]
    split <;> norm_num

def tilt := segmentLaw.withDensity (fun t => ENNReal.ofReal (weight t))

lemma tilt_le : tilt ≤ ENNReal.ofReal (31/16) • segmentLaw := by
  rw [tilt,← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun t =>
    ENNReal.ofReal_le_ofReal (weight_bounds t).2)

lemma le_tilt : ENNReal.ofReal (1/16) • segmentLaw ≤ tilt := by
  rw [tilt,← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun t =>
    ENNReal.ofReal_le_ofReal (weight_bounds t).1)

lemma tilt_eval (f : ℝ → ℝ) :
    (∫ t, f t ∂tilt) = ∫ t, weight t * f t ∂segmentLaw := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul weight_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nn _),smul_eq_mul]

lemma segment_eval (f : ℝ → ℝ) :
    (∫ t, f t ∂segmentLaw) = (1/2:ℝ) * ∫ t in (-1:ℝ)..1, f t := by
  rw [segmentLaw,uniform,integral_smul_measure,unitSegment,Real.volume_Icc,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]
  norm_num

lemma turn_half {f : ℝ → ℝ} (hf : Integrable f segmentLaw) :
    (∫ t, f t ∂segmentLaw) = (1/2:ℝ) * ∫ t in (0:ℝ)..1, f t + f (-t) := by
  have hi : IntegrableOn f (Icc (-1:ℝ) 1) :=
    (integrable_smul_measure (by rw [unitSegment,Real.volume_Icc]; simp)
      (by rw [unitSegment,Real.volume_Icc]; simp) |>.mp hf)
  have h1 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hi.mono_set (Icc_subset_Icc_left (by norm_num))
  have h2 : IntervalIntegrable f volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hi.mono_set (Icc_subset_Icc_right zero_le_one)
  have h3 : IntervalIntegrable (fun t => f (-t)) volume 0 1 := by
    simpa using (h2.comp_sub_left 0).symm
  rw [segment_eval,intervalIntegral.integral_add h1 h3,
    intervalIntegral.integral_comp_neg,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals h2 h1]

lemma weighted_int {f : ℝ → ℝ} (hf : Integrable f segmentLaw) :
    Integrable (fun t => weight t * f t) segmentLaw :=
  hf.bdd_mul weight_meas.aestronglyMeasurable (c := 31/16) (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_nn _)]
    exact (weight_bounds _).2)

lemma neg_segment : MeasurePreserving Neg.neg segmentLaw segmentLaw := by
  have ht := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : Neg.neg ⁻¹' unitSegment = unitSegment := by
    ext x
    change -x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (-1:ℝ) 1
    simp only [mem_Icc]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have hh := ht.restrict_preimage (s := unitSegment) measurableSet_Icc
  rw [he] at hh
  exact hh.smul_measure _

lemma sum_tilt {f : ℝ → ℝ} (hf : Integrable f segmentLaw) :
    (∫ t, f t ∂tilt) + (∫ t, f (-t) ∂tilt) = 2 * ∫ t, f t ∂segmentLaw := by
  have hm := neg_segment
  rw [tilt_eval,tilt_eval]
  have he := hm.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t => weight t * f (-t))
  simp only [neg_neg] at he
  rw [← he]
  have hi : Integrable (fun t => weight (-t) * f t) segmentLaw :=
    hf.bdd_mul (weight_meas.comp measurable_neg).aestronglyMeasurable
      (c := 31/16) (Eventually.of_forall fun t => by
        change ‖weight (-t)‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (weight_nn _)]
        exact (weight_bounds _).2)
  rw [← integral_add (weighted_int hf) hi,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [← add_mul,weight_pair])

lemma tilt_prob : IsProbabilityMeasure tilt := by
  have := segment_body.prob volume
  have : IsFiniteMeasure tilt := ⟨by
    refine lt_of_le_of_lt (tilt_le univ) ?_
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hs := sum_tilt (f := fun _ => 1) (integrable_const _)
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hs
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one]
  change tilt.real univ = 1
  linarith

end Wang.SignTest
