import Mathlib
namespace LiftTest
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem proxy (y x : E) (p r : ℝ) (hy : ‖y‖^2=1) (hx : ‖x‖^2=p)
    (hp : ⟪x,y⟫ = p) (hr : r ≤ 2*‖x-p • y‖^2) : (p+r)/2 ≤ 9/16 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,hp,hx,hy] at hr
  nlinarith [sq_nonneg (p-3/4)]
theorem priced (g v m n : ℝ) (hm : m ≤ g-g^2) (hn : n ≤ g-g^2)
    (hv : v ≤ m+n) : v ≤ 1/2 := by
  nlinarith [sq_nonneg (g-1/2)]
theorem gap : 9/16 + 1/8 < ((2+Real.sqrt 2)/4)^2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
theorem sum_gap (t x y p : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (hx : x ≤ y)
    (hp : 9/16 + 1/8 < p) :
    (1-t)*x+t*(2*(9/16)) + t/4 < (1-t)*y + t*(2*p) := by
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
             mul_lt_mul_of_pos_left hp ht]
#print axioms proxy
#print axioms priced
#print axioms gap
#print axioms sum_gap
end LiftTest
