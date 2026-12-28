import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CAProfile

-- Choosing the derivative terms in two orders in (1).
theorem rowWeight (n h i : ℕ) (hi : i ≤ h) (hh : h ≤ n) :
    n.choose i * (n-i).choose (n-h) = n.choose h * h.choose i := by
  rw [Nat.choose_mul hi, ← Nat.choose_symm (show n-h ≤ n-i by omega)]
  congr 2
  omega

theorem adjacentWeight (d l : ℕ) (hl : 1 ≤ l) :
    d.choose l * l = d * (d-1).choose (l-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_mul (n:=d) hl

theorem raisedDigit (h a e : ℚ) (hh : e-1 < h) (ha : h ≤ a)
    (hu : a ≤ e-1) : False := by linarith

theorem slopeGap (a b c p : ℚ) (h : 1 < p*(1+a-b))
    (hbc : b ≤ c) : 1+b-c < p*(1+a-b) := by linarith

theorem uniformGap (x y a b : ℚ) (hx : a ≤ x) (hy : y ≤ b)
    (hg : b < a+1) : y < x+1 := by linarith

theorem slopeComparison (g t s : ℚ) (h : s < g) :
    t-g < t-s := by linarith

theorem strictMonomial (k d u a b : ℚ) (hk : d < k) (hu : 0 < u)
    (ha : a ≤ b) : a+d*u < b+k*u := by
  linarith only [ha,mul_pos (sub_pos.mpr hk) hu]

theorem lowGrid (a k g r t : ℚ) (h : (g-r)*t=1) :
    a+(k-g)*t=(a-1)+(k-r)*t := by linear_combination -h

theorem highFirst (j : ℚ) : 2/7+3/2 = (25/14:ℚ) ∧ 7*j*(2/7)=2*j := by
  constructor <;> ring

theorem triangularError (u a w : ℚ) (hu : 0 < u) (ha : w ≤ a) :
    w < a+u := by linarith

theorem upperBlock (d t : ℚ) (h : t/6 < d) : 2*t < 12*d := by linarith

theorem longTail (d t h : ℚ) (hd : t/6 < d) (ht : 1 ≤ t) (hh : 13 ≤ h) :
    t-1 < h*d-t-(h-2)/12 := by
  have a := mul_pos (show 0<h by linarith) (sub_pos.mpr hd)
  have b := mul_nonneg (show 0≤h-12 by linarith) (sub_nonneg.mpr ht)
  linarith only [a,b,hh]

theorem perturbFive (u : ℚ) :
    5*(1+u)-(1+u)^5=4-10*u^2-10*u^3-5*u^4-u^5 := by ring

theorem baseFactor (X : ℚ) :
    1-X+X*(X-1)/2-X*(X-1)*(X-2)/6+
    X*(X-1)*(X-2)*(X-3)/18-X*(X-1)*(X-2)*(X-3)*(X-4)/72
    = -(X-1)*(X-2)^2*(X-3)*(X-6)/72 := by ring

theorem directCorrection (X : ℚ) :
    -(X-1)*(X-2)*(X-3)*(X-6)/72+(X-2)/18
      = -(X-2)^2*(X^2-8*X+11)/72 := by ring

theorem secondConstraint (x y z a b c : ℚ) (h : x+y+z+a+b+c=0) :
    x/30 + 2*x/20 + 2*(x+y)/30 + 2*(x+y+z)/42 +
    2*(x+y+z+a)/56 + 2*(x+y+z+a+b)/72 + 2*(x+y+z+a+b+c)/90
    = 8*x/15 + 2*y/5 + z/3 + 2*a/7 + b/4 + 2*c/9 := by
  linear_combination (-1/5:ℚ)*h

theorem distinctWeights (k : ℚ) : 8*(k-2)-30=8*k-46 := by ring

theorem directionPair (v w : ℚ) :
    -(5/2)*v^2-5*w^2 = -(5/2)*(v^2+2*w^2) := by ring

theorem firstInteger (t b : ℕ) (hl : t < 3*b) (hu : 5*b < 2*t) :
    8 ≤ t := by omega

end CAProfile

#print axioms CAProfile.rowWeight
#print axioms CAProfile.adjacentWeight
#print axioms CAProfile.raisedDigit
#print axioms CAProfile.slopeGap
#print axioms CAProfile.uniformGap
#print axioms CAProfile.slopeComparison
#print axioms CAProfile.strictMonomial
#print axioms CAProfile.lowGrid
#print axioms CAProfile.highFirst
#print axioms CAProfile.triangularError
#print axioms CAProfile.upperBlock
#print axioms CAProfile.longTail
#print axioms CAProfile.perturbFive
#print axioms CAProfile.baseFactor
#print axioms CAProfile.directCorrection
#print axioms CAProfile.secondConstraint
#print axioms CAProfile.distinctWeights
#print axioms CAProfile.directionPair
#print axioms CAProfile.firstInteger
