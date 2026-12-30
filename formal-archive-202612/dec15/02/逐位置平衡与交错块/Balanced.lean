import Mathlib

namespace Balanced

theorem walshCost (τ d x y g h r p q : ℝ)
    (cubic : 2 = τ*(1+2*d+τ)) :
    τ*((1+2*d+τ)*(x+y) - (2*r+d*(x+(g+h)/2+p+q))) =
    (2*τ^2*x+2*y-(1-τ^2)*(g+h)-τ*(2*r-(1-τ)*(p+q))) +
      τ*(1+d-τ)*(x+(g+h)/2-p-q) := by
  linear_combination (-y+(g+h)/2) * cubic

theorem generalSplit (τ d n g r f a b c : ℝ)
    (cubic : 2 = τ*(1+2*d+τ))
    (link : 2*f = 2*r+g-2*a-b) :
    τ*((1+2*d+τ)*n-r-d*(g-a)) =
     (2*n-(1-τ^2)*g-r+(1-τ)*f-(1-τ)^2*(f-r+c)) +
     (1-τ)*(τ/2*b+(1-τ)*c)+τ*(1-τ+d)*a := by
  linear_combination (-n+g/2) * cubic - τ*(1-τ)/2 * link

theorem diagonalize (d s x y z : ℝ) :
    (d/2+3/2)*(x+y)+d/2*x-6*(x/4+3*y/4+z/2)
      +s*((2+d)*(x/2-y/2+z)+d/2*(x+y)) =
    (d+s*(1+d))*x+(d/2-3-s)*y+(s*(2+d)-3)*z := by
  ring

theorem determinants (d : ℝ) (lo : 19/10 ≤ d) (hi : d ≤ 191/100) :
    0 < (4-2*d)*(9-d/2)-3*(d-1)^2/4 ∧
    0 < 6*(7-d/2)-3*(5+d)^2/4 ∧ d/2+2+6/4 < 5 := by
  have k := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)
  constructor
  · nlinarith [sq_nonneg (d-191/100)]
  constructor
  · nlinarith
  · linarith

theorem complete (a b c x y z : ℝ) (ha : 0 < a)
    (det : 3*b^2 ≤ a*c) (hy : 0 ≤ y)
    (sq : 0 ≤ a^2*x + 2*a*b*z + 3*b^2*y) :
    0 ≤ a*x+2*b*z+c*y := by
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith [mul_le_mul_of_nonneg_right det hy]

#print axioms walshCost
#print axioms generalSplit
#print axioms diagonalize
#print axioms determinants
#print axioms complete
end Balanced
