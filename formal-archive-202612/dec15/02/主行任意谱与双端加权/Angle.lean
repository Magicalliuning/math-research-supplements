import Mathlib

namespace AngleCharge

theorem angular_square (A B a b p r z : ℝ)
    (ha : 0 < A) (hb : 0 < B) (h : p*z = a-r*b) :
    (A*B*p^2/(B+A*r^2))*z^2 ≤ A*a^2+B*b^2 := by
  have hp : 0 < B + A*r^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  have he : A*B*p^2*z^2 = A*B*(a-r*b)^2 := by
    rw [← h]
    ring
  rw [he]
  nlinarith only [sq_nonneg (A*a*r+B*b)]

theorem high (p : ℝ) (lo : 99/100 ≤ p) (hi : p ≤ 1) :
    41500 ≤ (49520*6000*p^2)/(6000+49520*(1-p^2)) := by
  have h : p^2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < 6000+49520*(1-p^2))]
  nlinarith

theorem absorb (l z h : ℝ) :
    38500*l*h ≤ 7500*h^2 + 364000*(l-z)^2 + 486483*z^2-158208*l^2 := by
  linarith only [sq_nonneg (850483*z-364000*l),sq_nonneg (15000*h-38500*l),
    sq_nonneg l]

theorem convexPair (base a b x y : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h00 : 0 ≤ base) (h01 : 0 ≤ base+b)
    (h10 : 0 ≤ base+a) (h11 : 0 ≤ base+a+b) :
    0 ≤ base+x*a+y*b := by
  have z : ∀ t : ℝ, 0 ≤ t → 0 ≤ t+a → 0 ≤ t+x*a := by
    intro t ht hta
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') ht, mul_nonneg hx hta]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy') (z base h00 h10),
    mul_nonneg hy (z (base+b) h01 (by linarith))]

#print axioms angular_square
#print axioms high
#print axioms absorb
#print axioms convexPair
end AngleCharge
