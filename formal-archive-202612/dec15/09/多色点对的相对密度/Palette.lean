import Mathlib.Tactic
namespace Erdos564Palette

/-- Change of normalization in the one-coordinate signal. -/
theorem signal_norm (m a x : ℝ) (ha : 0 ≤ a) :
    m * (1+a)/3 * |(1+x)/(1+a) - 1| = m/3 * |x-a| := by
  have hp : 0 < 1+a := by linarith
  rw [show (1+x)/(1+a) - 1 = (x-a)/(1+a) by field_simp; ring,
    abs_div, abs_of_pos hp]
  field_simp

/-- A cost can be charged to a contrary pair using linear terms. -/
theorem charge (s x z : ℝ) (hs : 0 < s) (hx : 0 ≤ x)
    (score : s ≤ 12*Real.sqrt x + 6*z) :
    1 ≤ 144*x/s^2 + 12*z/s := by
  have h : 0 ≤ (12*Real.sqrt x - s)^2 := sq_nonneg _
  have h' : s^2 ≤ 144*x + 12*z*s := by
    nlinarith [Real.sq_sqrt hx, mul_le_mul_of_nonneg_right score hs.le]
  field_simp
  linarith

/-- A label with small average degree permits the next pruning step. -/
theorem prune (k h s e : ℝ) (hk : 0 < k) (hh : 2 ≤ h)
    (hs : s = h*k) (low : 4*k*e < s^2) :
    k*(s+2*e) ≤ s^2 := by
  have he : 2*k ≤ s := by nlinarith
  have hp : 0 < s := by linarith
  nlinarith [mul_le_mul_of_nonneg_right he hp.le]

/-- Independence at most R, with the average-degree bound cross-multiplied. -/
theorem edges (R z n e : ℝ) (hr : 0 < R) (big : 4*R ≤ z)
    (half : z ≤ 2*n) (indep : n^2 ≤ R*(n+2*e)) :
    z^2 ≤ 16*R*e := by
  have hn : 2*R ≤ n := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ n by linarith)]

/-- Recover an unweighted bound from a random transversal. -/
theorem unweight (m R z e E : ℝ) (hm : 0 < m) (hr : 0 < R)
    (low : z^2/(32*R) ≤ E) (high : E ≤ e/m^2) :
    (z*m)^2 ≤ 32*R*e := by
  have h := (div_le_div_iff₀ (show 0 < 32*R by positivity)
    (show 0 < m^2 by positivity)).mp (low.trans high)
  nlinarith

#print axioms signal_norm
#print axioms charge
#print axioms prune
#print axioms edges
#print axioms unweight
end Erdos564Palette
