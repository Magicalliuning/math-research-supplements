import Mathlib

namespace YangMillsStapleInfluence
open MeasureTheory Filter Set
noncomputable section

/-- With all other links fixed the normalized SU(2) one-link weight
is exponential in a real coordinate. On the wrong hemisphere this
weight is at most one. -/
theorem hemisphere (μ : Measure ℝ) [IsProbabilityMeasure μ] {β : ℝ} (b : 0 ≤ β) :
    (∫ x in Iic 0, Real.exp (β*x) ∂μ) ≤ 1 := by
  have a : ∀ᵐ x ∂μ.restrict (Iic (0:ℝ)), Real.exp (β*x) ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_Iic] with x hx
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos b hx)
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    (integrable_const (μ:=μ.restrict (Iic (0:ℝ))) (1:ℝ)) a).trans (by
      simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
      exact measureReal_le_one)

theorem wrong_sign {mass Z v β : ℝ} (m : mass ≤ 1) (hv : 0 < v)
    (cap : v*Real.exp (β/2) ≤ Z) :
    mass / Z ≤ Real.exp (-β/2)/v := by
  have hz : 0 < Z := (mul_pos hv (Real.exp_pos _)).trans_le cap
  rw [show -β/2=-(β/2) by ring,Real.exp_neg]
  apply (div_le_iff₀ hz).mpr
  have h := mul_le_mul_of_nonneg_left cap (show 0 ≤ (Real.exp (β/2))⁻¹/v by positivity)
  have eqn : (Real.exp (β/2))⁻¹/v*(v*Real.exp (β/2))=1 := by field_simp
  exact m.trans (eqn ▸ h)

theorem tv_witness {p q ε : ℝ} (correct : 1-ε ≤ p) (wrong : q ≤ ε) :
    1-2*ε ≤ |p-q| := by exact (by linarith : 1-2*ε ≤ p-q).trans (le_abs_self _)

theorem radial_cost {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) : 1-x ≤ 1-x^2 := by
  nlinarith [mul_nonneg h (sub_nonneg.mpr u)]

theorem near_flat_tv {p q : ℝ} (correct : 1-144/(32:ℝ)^2 ≤ p)
    (wrong : q ≤ 144/(32:ℝ)^2) : (23:ℝ)/32 ≤ |p-q| := by
  have h := tv_witness correct wrong
  norm_num at h ⊢
  exact h

theorem accepted_ball {a b : ℝ} (ha : |a| ≤ 9) (hb : |b| ≤ 32) :
    ((|a|+|b|)^2)/2 < 1024 := by
  have h : |a|+|b| ≤ 41 := by linarith
  nlinarith [sq_nonneg (41-(|a|+|b|)),mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 41+(|a|+|b|) by positivity)]

end
end YangMillsStapleInfluence
