import Mathlib
namespace Avoid
variable (g k z h t a b c l : ℝ)

theorem slack (hh0 : 0 ≤ h) (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hh : h ≤ 1) (hm : g+k+(1+h)*z ≤ 1) (hp : h*z^2 ≤ g*k) :
    (k+h*z)*z ≤ k*(1-(k+h*z)) ∧ (k+h*z)^2 ≤ k := by
  have hi : (k+h*z)*z ≤ k*(1-(k+h*z)) := by
    nlinarith only [hp,mul_le_mul_of_nonneg_left hm hk]
  refine ⟨hi,?_⟩
  have hs : 0 ≤ k+h*z := by positivity
  nlinarith only [hi, mul_nonneg (mul_nonneg hs hz) (sub_nonneg.mpr hh)]

theorem transmit (A B U W T : ℝ) (ha : A=g+h*z) (hb : B=k+h*z) :
    A*U+B*W+z*(U+W-(1+h)*T)=g*U+k*W+(1+h)*z*(U-(T-W)) := by
  rw [ha,hb]; ring

theorem output (hk : 0 < k) (ha : 0 < a)
    (hp : t*z^2 ≤ g*k) (hh : t*(l-a)^2 ≤ a*c) :
    t*k*a*(z/k-(l-a)/a)^2 ≤ g*a+k*c+2*t*z*(a-l) := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg a),
    mul_le_mul_of_nonneg_right hh (sq_nonneg k)]

theorem right (hg : 0 ≤ g) (hk : 0 < k) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu : l^2 ≤ a*b)
    (hp : t*z^2 ≤ g*k) (hc : t*(l-b)^2 ≤ b*c) :
    t*(k*(l-b)+z*l)^2 ≤ k*b*(g*a+k*c+2*t*z*(a-l)) := by
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg l),
    mul_le_mul_of_nonneg_left hu (mul_nonneg hg hk.le),
    mul_le_mul_of_nonneg_left hc (sq_nonneg k),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg ht hz) hk.le)]

theorem other (ha : 0 < a) (hl : 0 < l) (hu : l^2 ≤ a*b) :
    (l-a)/a ≤ (b-l)/l := by
  field_simp
  nlinarith only [hu]

theorem compose (g₁ k₁ z₁ g₂ k₂ z₂ t₁ : ℝ) (ht : t₁=1+h) :
    g₁*(k₂*b)+k₁*(g₂*a+k₂*c+t₁*z₂*(a-l))+t₁*z₁*(k₂*b-(k₂+h*z₂)*l)
    = k₁*k₂*c+k₁*g₂*a+k₂*g₁*b+t₁*(k₁*z₂*(a-l)+k₂*z₁*(b-l)-h*z₁*z₂*l) := by
  rw [ht]; ring

#print axioms slack
#print axioms transmit
#print axioms output
#print axioms right
#print axioms other
#print axioms compose
end Avoid
