import Mathlib
namespace PolarBridge
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem split (m n z : E) :
    ⟪m,n⟫ / 4 = ⟪z,m+n⟫/2 - ‖z‖^2/2 -
      (‖m‖^2+‖n‖^2)/8 + ‖z - (2:ℝ)⁻¹ • (m+n)‖^2/2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow, norm_add_sq_real]
  norm_num
  ring
theorem scale (s p t : ℝ) (hs : 1 < s) :
    t*p/2 - (s+1)*t^2/8 =
    p^2/(2*(s+1)) - (s+1)/8*(t-2*p/(s+1))^2 := by
  have : 0 < s+1 := by linarith
  field_simp
  ring
theorem polar_loss (p q r m s : ℝ) :
    (p - q/2)/2 - s*r/8 + (r-m)/8 =
    p/2 - (s-1)*r/8 - (2*q+m)/8 := by ring
theorem cell (z F G H K x y u : ℝ) (hz : z = u + F^2/(2*K)*u + G^2/(2*H)*u)
    (hh : 0 < H) (hk : 0 < K) :
    2*H*x^2 + 2*K*y^2 + (z+F*y-G*x)^2 - z*u =
    2*H*(x-u*G/(2*H))^2+2*K*(y+u*F/(2*K))^2+(z+F*y-G*x-u)^2 := by
  rw [hz]
  field_simp
  ring
#print axioms split
#print axioms scale
#print axioms polar_loss
#print axioms cell
end PolarBridge
