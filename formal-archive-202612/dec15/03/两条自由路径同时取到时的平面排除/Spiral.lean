import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spiral
theorem expand (x : ℝ) :
 3*x + x*(1+x^2)*(3-x^2) + x*(1+x^2)^2*(3-4*x^2)
  + x*(1+x^2)^3*(3-9*x^2+x^4) + x*(1+x^2)^4*(3-16*x^2+6*x^4) =
 15*x-63*x^5-85*x^7-31*x^9+9*x^11+6*x^13 := by ring

theorem substitute (A a b d : ℝ) (h : A*(a-b*d) = a^2+b^2) :
 A*b*(A*(A+a-1)*(b+a*d)-18*d) =
 (a^2+b^2)*(A*(A^2-A+a-a^2)+18)-18*a*A := by
 have e : A*b*d = A*a-(a^2+b^2) := by linarith
 calc
    _ = A^2*(A+a-1)*b^2 + (A*(A+a-1)*a-18)*(A*b*d) := by ring
    _ = _ := by rw [e]; ring

theorem chordCost (A a b d : ℝ) (h : A ≥ 5/2) (k : A ≤ 3) (ha : 0 < a) :
 min ((5/2)*(5/2+a-1)*(b+a*d)) (3*(3+a-1)*(b+a*d)) ≤
 A*(A+a-1)*(b+a*d) := by
 by_cases z : b+a*d ≥ 0
 · apply le_trans (min_le_left _ _)
   apply mul_le_mul_of_nonneg_right _ z
   nlinarith [mul_nonneg (show 0 ≤ A-5/2 by linarith) ha.le]
 · apply le_trans (min_le_right _ _)
   apply mul_le_mul_of_nonpos_right _ (le_of_not_ge z)
   nlinarith [mul_nonneg (show 0 ≤ 3-A by linarith) ha.le,
     mul_nonneg (show 0 ≤ 3-A by linarith) (show 0 ≤ A by linarith)]

theorem extra (x r R : ℝ) (hx : 0 ≤ x) :
 4*(x*(r*R-r^2)) ≤ x*R^2 := by
 nlinarith [mul_nonneg hx (sq_nonneg (R-2*r))]
#print axioms expand
#print axioms substitute
#print axioms chordCost
#print axioms extra
end Spiral
