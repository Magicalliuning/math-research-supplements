import Mathlib
namespace PerfectSector

theorem decomposition (s t v j k b h f u : ℝ) (ht : t*s=2)
    (hb : b=v-j-f) :
    (1+t)*v-2*j+s*h-4*k-2*u =
    (1-t)*(v-2*j)+2*t*f+s*(h-2*t*k+t^2*b)-2*u := by
  linear_combination (2*k - t*b)*ht - 2*t*hb

theorem restricted (s x h u : ℝ)
    (hu : u ≤ h) (hh : h ≤ x) :
    (s-2)*x ≤ s*x-2*u := by
  linarith only [hu,hh]

theorem extraction (a b t : ℝ) :
    (a+t*b/2)^2 ≤ (1+t/4)*(a^2+t*b^2) ↔ 0 ≤ t*(a-2*b)^2 := by
  constructor <;> intro h <;> linarith

theorem pay (t s d r f : ℝ) (ht : t*s=2)
    (hp : 0 < t) (hq : t < 1)
    (he : f ≤ (1+t/4)*(2*r+t*d)) :
    4*(1-t)/(t*(4+t))*f ≤ (s-2)*r+(1-t)*d := by
  have hg := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(1-t) by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < t*(4+t))]
  linear_combination hg - (4+t)*r*ht

theorem coeff (s t : ℝ) (hs : 519/100 < s) (ht : s*t=2) :
    8/(s+1) < 13/10 ∧ 29/20 < 4*(1-t)/(t*(4+t)) := by
  have hp : 0 < t := by nlinarith
  have hl : t < 200/519 := by nlinarith
  constructor
  · rw [div_lt_iff₀ (by linarith : 0 < s+1)]
    linarith
  · rw [lt_div_iff₀ (by positivity : 0 < t*(4+t))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ 200/519+t by linarith)]

theorem gram (d c p q x y : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (p*x+q*y)^2 ≤ (p^2/(2*d)+q^2/c)*(2*d*x^2+c*y^2) := by
  field_simp
  nlinarith [sq_nonneg (c*p*y-2*d*q*x)]

#print axioms decomposition
#print axioms restricted
#print axioms extraction
#print axioms pay
#print axioms coeff
#print axioms gram
end PerfectSector
