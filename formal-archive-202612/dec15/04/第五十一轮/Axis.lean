import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
namespace Axis51
variable {K : Type} [Field K] (h5 : (5:K)=0)

theorem square_four (s t a b c d : K) :
    t^4*(t^4*a^2 - s*t^3*(2*a*b) + s^2*t^2*(b^2+2*a*c)
      - s^3*t*(2*a*d+2*b*c) + s^4*(c^2+2*b*d)) =
    (t^4*a-s*t^3*b+s^2*t^2*c-s^3*t*d)^2 +
      2*s^5*t^3*c*d - s^6*t^2*d^2 := by ring

include h5 in
theorem functional (u w a b : K) :
    u*(4*u^3*w*a+u^4*b)+w*(u^4*a)=u^5*b := by
  linear_combination u^4*w*a*h5

include h5 in
theorem mixed (u v w : K) :
    w^4 + 8*u*v*w^3 + 6*u^2*v^2*w^2 = w^2*(w-u*v)^2 := by
  linear_combination (2*u*v*w^3+u^2*v^2*w^2)*h5

theorem split (u v w : K) (hw : w ≠ 0) (h : w^2*(w-u*v)^2=0) :
    w=u*v := by
  by_contra e
  exact mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero 2 (sub_ne_zero.mpr e)) h

theorem error_low (e a d g : ℤ) (ha : 0 ≤ a) (he : 5*a ≤ e) (hd : 2*a ≤ d) :
    d+10*min a g ≤ e+d+5*a ∧
    d+10*min a g ≤ e+d+a+min (5*g) (e+d) := by
  omega

theorem error_high (e a d g : ℤ) (he : e < 5*a) (hg : 5*g ≤ e)
    (hd : 2*a ≤ d) (ha : 0 < a) :
    d+10*g ≤ e+d+5*a ∧ d+10*g ≤ e+d+a+min (5*g) (e+d) := by
  omega

theorem six (e b : ℤ) (hb : 0 < b) (h : 3*b ≤ e) :
    0 ≤ e-3*b ∧ 0 ≤ 2*e-6*b ∧ 0 < 4*e-8*b ∧
    2*e-6*b < 3*e-7*b ∧ 2*e-6*b < 4*e-10*b := by
  omega

#print axioms square_four
#print axioms functional
#print axioms mixed
#print axioms split
#print axioms error_low
#print axioms error_high
#print axioms six
end Axis51
