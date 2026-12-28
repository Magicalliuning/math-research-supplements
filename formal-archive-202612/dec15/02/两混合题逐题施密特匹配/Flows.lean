import Mathlib

namespace Matching

open scoped RealInnerProductSpace

theorem flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : ℝ) (u v : E) :
    ‖x • v - y • u‖^2 + ‖x • u - y • v‖^2 =
      (‖u‖^2+‖v‖^2)*(x-y)^2 + 2*x*y*‖u-v‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v u]
  ring

theorem cut (x y : ℝ) 
    (h : x ≤ 1/2) (k : 1/2 ≤ y) :
    1 ≤ 4*(1-x)*y := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem delete (x y e : ℝ) (h : 0 ≤ e) :
    e*y^2 ≤ 2*e*x^2 + 2*e*(x-y)^2 := by
  nlinarith only [mul_nonneg h (sq_nonneg (2*x-y))]

theorem neighboring (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by
  nlinarith [sq_nonneg (x+y-2*z)]

theorem signs (x y a b : ℝ) (h : ∀ s : ℝ, s = -1 ∨ s = 1 → s*(x-y) ≤ a+b) :
    |x-y| ≤ a+b := by
  rw [abs_le]
  constructor
  · linarith [h (-1) (Or.inl rfl)]
  · linarith [h 1 (Or.inr rfl)]

#print axioms flow
#print axioms cut
#print axioms delete
#print axioms neighboring
#print axioms signs

end Matching
