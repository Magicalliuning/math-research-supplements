import Mathlib
namespace YangMillsThermalInfluence
noncomputable section

/-- The actual heat-bath resampling calculation reduces the independent
normal comparison to a spherical band in four real dimensions. -/
theorem spherical_band {x r : ℝ} (total : 0 < x^2+r^2) :
    72*x^2 ≤ r^2 ↔ x^2/(x^2+r^2) ≤ 1/73 := by
  rw [div_le_iff₀ total]
  constructor <;> intro h <;> linarith

theorem average_row :
    1 < 18*((2/Real.pi)*(Real.arcsin (1/Real.sqrt 73)+Real.sqrt 72/73)) := by
  have h73 : 0 < Real.sqrt 73 := Real.sqrt_pos.2 (by norm_num)
  have lt9 : Real.sqrt 73 < 9 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73)]
  have h72 : 8 < Real.sqrt 72 := by nlinarith [Real.sqrt_nonneg 72,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 72)]
  have arg : 1/9 < 1/Real.sqrt 73 := one_div_lt_one_div_of_lt h73 lt9
  have asin : (1:ℝ)/9 < Real.arcsin (1/Real.sqrt 73) := by
    have one : (1:ℝ) ≤ Real.sqrt 73 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73)]
    have sn := Real.sin_le (show 0 ≤ Real.arcsin (1/Real.sqrt 73) from Real.arcsin_nonneg.mpr (by positivity))
    rw [Real.sin_arcsin (by linarith : -(1:ℝ) ≤ 1/Real.sqrt 73) ((div_le_one h73).mpr one)] at sn
    exact arg.trans_le sn
  have factor : 1/2 < 2/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have mul := mul_lt_mul_of_pos_right factor (show 0 < Real.arcsin (1/Real.sqrt 73)+Real.sqrt 72/73 by linarith)
  linarith

end
end YangMillsThermalInfluence
