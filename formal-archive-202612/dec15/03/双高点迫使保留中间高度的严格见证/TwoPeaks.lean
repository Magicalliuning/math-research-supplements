import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace TwoPeaks
-- h = r + d and s = d - r.  The indispensable lower cost is u*(3-s).
theorem optimum (x z r d : ℝ) (hd : 0 < d) (hz : 0 ≤ z)
    (h : d*z ≤ r+d-x) :
    z*(x+d-r) ≤ d ∧ (z*(x+d-r) = d ↔ x = r ∧ z = 1) := by
  have aux : d*z*(x+d-r) ≤ d^2 - (x-r)^2 ∨ z*(x+d-r) ≤ 0 := by
    by_cases hp : 0 ≤ x+d-r
    · left
      linarith [mul_le_mul_of_nonneg_right h hp]
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hz (le_of_not_ge hp))
  constructor
  · rcases aux with q|q
    · apply le_of_mul_le_mul_left _ hd
      linarith [sq_nonneg (x-r)]
    · linarith
  constructor
  · intro eq
    have e : x = r := by
      rcases aux with q|q
      · have f := congrArg (fun t : ℝ => d*t) eq
        nlinarith only [f,q,sq_nonneg (x-r)]
      · linarith
    refine ⟨e, ?_⟩
    rw [e] at eq
    exact mul_right_cancel₀ hd.ne' (show z*d = 1*d by linarith)
  · rintro ⟨rfl,rfl⟩
    ring

theorem gap (x z r d : ℝ) (hd : 0 < d) (hr : r < 1) (hx : 1 ≤ x)
    (h : d*z ≤ r+d-x) :
    d*(z*(x+d-r)-d) ≤ -(1-r)^2 := by
  have hp : 0 < x+d-r := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h hp.le,
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+1-2*r by linarith)]

theorem cost (s r d : ℝ) (hs : s < 3) (e : s = d-r) :
    1*(r+s)+(d/(3-s))*(-3+s) = 0 := by
  have hn : 3-s ≠ 0 := by linarith
  field_simp
  rw [e]
  ring

theorem robust (x z r d c : ℝ) (hd : 0 < d) (hr : r < 1) (hx : 1 ≤ x)
    (h : d*z ≤ r+d-x) (hc : d*(d-c) < (1-r)^2) :
    z*(x+d-r)-c < 0 := by
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith [gap x z r d hd hr hx h]

theorem sample :
    (2:ℝ) = 1/2 + 3/2 ∧ (1:ℝ) = 3/2 - 1/2 ∧
    (3/2/(3-1):ℝ) = 3/4 ∧
    (3/2 * (3/2-2*(7/10)):ℝ) < (1-1/2)^2 ∧
    (3/2 - 2*(7/10):ℝ) = 1/10 ∧ (2/3 * 2-2*(7/10):ℝ) = -(1/15) := by norm_num
#print axioms optimum
#print axioms gap
#print axioms cost
#print axioms robust
#print axioms sample
end TwoPeaks
