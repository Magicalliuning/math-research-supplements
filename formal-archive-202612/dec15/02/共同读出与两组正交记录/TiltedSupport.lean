import Mathlib
namespace TiltedSupport

theorem principal (a m : ℝ) (hl : 0 ≤ a) (hu : a ≤ 1) (hm : 0 ≤ m) :
    a*(1-a)*m ≤ min a (1-a)*m ∧ min a (1-a)*m ≤ 2*a*(1-a)*m := by
  rcases le_total a (1-a) with h|h
  · rw [min_eq_left h]
    constructor <;> apply mul_le_mul_of_nonneg_right _ hm <;> nlinarith
  · rw [min_eq_right h]
    constructor <;> apply mul_le_mul_of_nonneg_right _ hm <;> nlinarith

theorem modulus (a b : ℝ) : (|a|-|b|)^2 ≤ (a-b)^2 := by
  rcases le_total 0 a with h|h <;> rcases le_total 0 b with g|g
  · rw [abs_of_nonneg h,abs_of_nonneg g]
  · rw [abs_of_nonneg h,abs_of_nonpos g]; nlinarith [mul_nonpos_of_nonneg_of_nonpos h g]
  · rw [abs_of_nonpos h,abs_of_nonneg g]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h g]
  · rw [abs_of_nonpos h,abs_of_nonpos g]; nlinarith

theorem count (h y z w v : ℝ) :
    3*y^2/4+4*h*y+2*h^2+2*(2*h^2+h*z/2+2*h*y+
      h^2+h*(v+2*y+5*w+6*y)+3*h^2+h*(3*w+y)+2*h*y)
    = 3*y^2/4+14*h^2+h*(30*y+2*v+16*w+z) := by ring

theorem residual (a t y z C : ℝ) :
   let b := 91/100*a
   (2*b*(a*y^2-t/2*Real.sqrt 2*y*z-C)-b^2*y^2) -
      (91/100*a^2*y^2-91/18*t^2*z^2-2*b*C)
    = 91/9*(9/100*a*y-t/2*Real.sqrt 2*z)^2 := by
  dsimp
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-91/36*t^2*z^2) * hr

theorem absorb (h y z w v : ℝ) :
    6/1000*y^2+1/100*z^2+7/50*v^2+1/500*w^2-
        (10*h^2+h*(17*y+z+v+10*w)) ≥
    3/1000*y^2+1/200*z^2+7/100*v^2+1/1000*w^2-50000*h^2 := by
  nlinarith only [sq_nonneg (3*y-8500*h),sq_nonneg (z-100*h),
      sq_nonneg (7*v-50*h),sq_nonneg (w-5000*h),sq_nonneg h]

#print axioms principal
#print axioms modulus
#print axioms count
#print axioms residual
#print axioms absorb
end TiltedSupport
