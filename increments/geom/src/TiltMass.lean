import SignedSegment

noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.SignTest

lemma piece_integral {f : ℝ → ℝ} (hf : Integrable f segmentLaw)
    (a b : ℝ → ℝ)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) (2/3), 31/16*f t + 1/16*f (-t) = a t)
    (h₂ : ∀ t ∈ Ioo (2/3:ℝ) 1, 4/16*f t + 28/16*f (-t) = b t) :
    (∫ t, f t ∂tilt) =
      (1/2:ℝ)*((∫ t in (0:ℝ)..2/3, a t)+(∫ t in (2/3:ℝ)..1, b t)) := by
  let g := fun t => weight t * f t
  let j := fun t : ℝ => g t + g (-t)
  have h₁' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (2/3)) : j t = a t := by
    unfold j g weight
    rw [if_neg ht.1.ne',if_pos ht.1,if_pos ht.2.le,if_neg (neg_neg_of_pos ht.1).ne,
      if_neg (not_lt.mpr (neg_neg_of_pos ht.1).le),neg_neg,if_pos ht.2.le]
    exact h₁ t ht
  have h₂' (t : ℝ) (ht : t ∈ Ioo (2/3:ℝ) 1) : j t = b t := by
    have hp : 0 < t := lt_trans (by norm_num) ht.1
    unfold j g weight
    rw [if_neg hp.ne',if_pos hp,if_neg ht.1.not_ge,if_neg (neg_neg_of_pos hp).ne,
      if_neg (not_lt.mpr (neg_neg_of_pos hp).le),neg_neg,if_neg ht.1.not_ge]
    exact h₂ t ht
  have hi : IntegrableOn g (Icc (-1:ℝ) 1) :=
    (integrable_smul_measure (by rw [unitSegment,Real.volume_Icc]; simp)
      (by rw [unitSegment,Real.volume_Icc]; simp) |>.mp (weighted_int hf))
  have hm : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hi.mono_set (Icc_subset_Icc_left (by norm_num))
  have ht : IntervalIntegrable g volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hi.mono_set (Icc_subset_Icc_right zero_le_one)
  have hj : IntervalIntegrable j volume 0 1 := hm.add (by simpa using (ht.comp_sub_left 0).symm)
  have hl : 0 ≤ (2/3:ℝ) := by norm_num
  have hu : (2/3:ℝ) ≤ 1 := by norm_num
  have hi₁ : IntervalIntegrable j volume 0 (2/3) :=
    hj.mono_set (by rw [uIcc_of_le hl,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hu)
  have hi₂ : IntervalIntegrable j volume (2/3) 1 :=
    hj.mono_set (by rw [uIcc_of_le hu,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hl)
  have he₁ : (∫ t in (0:ℝ)..2/3, j t) = ∫ t in (0:ℝ)..2/3, a t := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hl]
    exact fun t ht => h₁' t ht
  have he₂ : (∫ t in (2/3:ℝ)..1, j t) = ∫ t in (2/3:ℝ)..1, b t := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hu]
    exact fun t ht => h₂' t ht
  rw [tilt_eval,turn_half (weighted_int hf),← he₁,← he₂,
    intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

lemma segment_inside : ∀ᵐ t ∂segmentLaw, t ∈ unitSegment := segment_body.support volume

lemma segment_int : Integrable (fun t => t) segmentLaw := by
  have := segment_body.prob volume
  apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
  filter_upwards [segment_inside] with t ht
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ht

lemma segment_mean : (∫ t, t ∂segmentLaw) = 0 := by
  rw [segment_eval,integral_id]
  norm_num

lemma tilt_mean : (∫ t, t ∂tilt) = 0 := by
  have he := piece_integral segment_int (fun t => (30/16:ℝ)*t)
    (fun t => (-24/16:ℝ)*t)
    (fun _ _ => by ring) (fun _ _ => by ring)
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_id]
  norm_num

lemma tilt_mass : tilt.real (Iic 0) = 5/16 := by
  have := segment_body.prob volume
  let f := (Iic (0:ℝ)).indicator (fun _ => (1:ℝ))
  have hi : Integrable f segmentLaw := (integrable_const _).indicator measurableSet_Iic
  have he (t : ℝ) (ht : 0 < t) : f t = 0 ∧ f (-t) = 1 :=
    ⟨indicator_of_notMem (show t ∉ Iic 0 from ht.not_ge) _,
      indicator_of_mem (show -t ∈ Iic 0 from (neg_neg_of_pos ht).le) _⟩
  have hl := piece_integral hi (fun _ => 1/16) (fun _ => 28/16)
    (fun t ht => by
      rw [(he t ht.1).1,(he t ht.1).2]; ring)
    (fun t ht => by
      obtain ⟨h,h'⟩ := he t (lt_trans (by norm_num) ht.1)
      rw [h,h']; ring)
  unfold f at hl
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_one,
    intervalIntegral.integral_const,intervalIntegral.integral_const] at hl
  norm_num [hl]

end Wang.SignTest
