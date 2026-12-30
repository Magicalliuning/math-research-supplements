import Mathlib.Tactic

namespace Erdos564TwoColors

/-- One step of contraction with all other signs fixed. -/
theorem one_sign (A B u v f g e : ℝ)
    (lip : |f - g| ≤ |u - v| / e) :
    (A + f) + (B - g) ≤
      max ((A + u/e) + (B - v/e)) ((B + v/e) + (A - u/e)) := by
  have hb := (le_abs_self (f - g)).trans lip
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), sub_div] at hb
    exact le_max_of_le_left (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, sub_div] at hb
    exact le_max_of_le_right (by linarith)

/-- Size of the uniform sample sufficient in the expectation estimate. -/
theorem sample_cost (m s e p T : ℝ) (hm : 0 < m) (hs : 0 < s) (he : 0 < e)
    (hp : 0 < p) (hT : 0 < T) (cost : 100*m ≤ e^2*s*p^2*T) :
    (2/e) * Real.sqrt (m/(s*T)) < p/2 := by
  have hh : 0 < s*T := by positivity
  have ha : m/(s*T) < (e*p/4)^2 := by
    rw [div_lt_iff₀ hh]
    nlinarith
  have hb := Real.sqrt_lt' (show 0 < e*p/4 by positivity) |>.mpr ha
  rw [div_mul_eq_mul_div, div_lt_iff₀ he]
  linarith

/-- Total mass removed at a greedy matching step. -/
theorem forbidden (r p n u i : ℝ) (hr : 0 < r) (hp : 0 < p)
    (hmin : 2 ≤ u) (left : p*n ≤ u) (used : i ≤ r*p^2*n/16) :
    i / (r*(u-1)) ≤ p/8 := by
  have hu : 0 < u-1 := by linarith
  rw [div_le_iff₀ (mul_pos hr hu)]
  have h := mul_le_mul_of_nonneg_left
    (show p*n ≤ 2*(u-1) by linarith) (show 0 ≤ r*p by positivity)
  nlinarith

/-- Conditioning away the previously used edges. -/
theorem conditional_bad (p b x : ℝ) (hp : 0 ≤ p) (small : p ≤ 1)
    (cost : b ≤ p/8) (bad : x ≤ p) :
    x/(1-b) ≤ 2*p := by
  rw [div_le_iff₀ (by linarith : 0 < 1-b)]
  nlinarith

#print axioms one_sign
#print axioms sample_cost
#print axioms forbidden
#print axioms conditional_bad

end Erdos564TwoColors
