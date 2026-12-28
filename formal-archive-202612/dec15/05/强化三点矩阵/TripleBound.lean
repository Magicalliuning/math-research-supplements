import Mathlib
namespace TripleBound
variable (a b c t m u v h : ℝ)

theorem shortBound (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 0 ≤ t)
    (ha : c*a ≤ t) (hb : c*b ≤ t) :
    a+b-(1+h)*t ≤ (1-h*c)*(a+b) := by
  nlinarith only [mul_nonneg hh (sub_nonneg.mpr ha), mul_nonneg hh (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hh') ht]

theorem young (hc : 0 ≤ c) (hab : 0 ≤ a*b) (ht : t^2 ≤ 2*a*b*c) :
    2*t*m ≤ a*b + 2*c*m^2 := by
  rcases hc.eq_or_lt with hz | hp
  · rw [← hz] at ht ⊢
    have ht0 : t = 0 := by nlinarith
    rw [ht0]
    linarith
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht, sq_nonneg (t - 2*c*m)]

theorem mixedLeft (hc : 0 ≤ c) (hm : 0 ≤ m) (hm' : m ≤ a+b)
    (ht : t^2 ≤ 2*a*b*c) (ht' : t^2 ≤ a*b) :
    0 ≤ 2*a*b + 2*c*m*(a+b) - t^2 - 2*t*m := by
  have hy := young a b c t m hc (le_trans (sq_nonneg t) ht') ht
  nlinarith only [hy,ht',mul_nonneg (mul_nonneg hc hm) (sub_nonneg.mpr hm')]

theorem mixedRight (hc : 0 ≤ c) (hm : 0 ≤ m) (hm' : m ≤ a+b)
    (ht : 2*t ≤ a+b) :
    0 ≤ 2*m*(a+b) + 2*c*m^2 - m^2 - 2*t*m := by
  nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm'),mul_nonneg hm (sub_nonneg.mpr ht),
    mul_nonneg hc (sq_nonneg m)]

theorem transmit (hc : 0 ≤ c) (hm : 0 ≤ m) (hm' : m ≤ a+b)
    (ht : t^2 ≤ 2*a*b*c) (ht' : t^2 ≤ a*b) (hs : 2*t ≤ a+b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u+v)*(u*t+v*m)^2 ≤ 2*(u*a+v*m)*(u*b+v*m)*(u*c+v) := by
  have hl := mixedLeft a b c t m hc hm hm' ht ht'
  have hr := mixedRight a b c t m hc hm hm' hs
  apply sub_nonneg.mp
  calc
    _ = u^3*(2*a*b*c-t^2) + u^2*v*(2*a*b + 2*c*m*(a+b) - t^2 - 2*t*m)
        + u*v^2*(2*m*(a+b) + 2*c*m^2 - m^2 - 2*t*m) + v^3*m^2 := by ring
    _ ≥ 0 := by
      have hd := sub_nonneg.mpr ht
      positivity

#print axioms shortBound
#print axioms young
#print axioms mixedLeft
#print axioms mixedRight
#print axioms transmit
end TripleBound
