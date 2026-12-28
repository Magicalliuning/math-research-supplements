import Mathlib
namespace OverlapRate

theorem square_root (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2) - (a*d+b*c)^2 = (a*c-b*d)^2 := by ring

theorem retained (x y p q z t e : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 2*z ≤ t)
    (hc : e ≤ 1-p*q) (hd : p*q ≤ 1) :
    (1+z*x)*(1+z*y)+(1+z*(1-x))*(1+z*(1-y))+t^2*p*q+2*t*z*e ≤
      (1+z)^2+1+t^2 := by
  have ha := mul_nonneg (sq_nonneg z)
    (add_nonneg (mul_nonneg hx (sub_nonneg.mpr hy')) (mul_nonneg hy (sub_nonneg.mpr hx')))
  have hb := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sub_nonneg.mpr hd)
  have hc' := mul_nonneg (mul_nonneg ht hz) (sub_nonneg.mpr hc)
  nlinarith only [ha,hb,hc']

theorem excess (z : ℝ) :
    2*((1+z/2)^2)^2 - ((1+z)^2+1) = 2*z+2*z^2+z^3+z^4/8 := by ring

theorem loss (L t : ℝ) :
    let m := (2-t-t^2)/4
    2*(2*L^2+t^2)-2*t*(L^2+2*t*L)-8*m*L=(L-1)*((4-2*t)*L-2*t^2) := by
  dsimp
  ring

theorem strict (L t : ℝ) (h : 1 < L) (ht : 0 < t) (h' : t < 1) :
    0 < (L-1)*((4-2*t)*L-2*t^2) := by
  apply mul_pos (by linarith)
  nlinarith [mul_pos (show 0 < 4-2*t by linarith) (sub_pos.mpr h)]

#print axioms square_root
#print axioms retained
#print axioms excess
#print axioms loss
#print axioms strict
end OverlapRate
