import Mathlib

namespace Phase04
open Finset
set_option maxHeartbeats 400000

/-- The centered spectral identity is assumed; the conclusion is the
    strict phase defect inequality, with constants for q=25. -/
theorem defect (P a b c M : ℝ)
    (hp : P < 49/625) (ha : 0 < a) (hb : 0 ≤ b)
    (hs : M + b + c = 4*a - 25/156*a^2)
    (hc : a^2 ≤ 169*(P - 1/13)*b) :
    M + c + 25/6*(a - 12/25)^2 < 24/25 := by
  have hpos : 0 < b := by
    by_contra! h
    have he := le_antisymm h hb
    rw [he, mul_zero] at hc
    exact (not_lt_of_ge hc) (sq_pos_of_pos ha)
  have ht := mul_lt_mul_of_pos_right hp hpos
  linarith

theorem ky_fan (a c M : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ M)
    (h : M + c + 25/6*(a - 12/25)^2 < 24/25) :
    301/25 < 13-a := by
  by_contra! he
  nlinarith [sq_nonneg (a-24/25)]

theorem diagonal (P s : ℝ) (hp : P < 49/625)
    (hh : s^2 + (1-s)^2/12 ≤ P) : 1/25 < s ∧ s < 37/325 := by
  have h : (s-1/25)*(s-37/325) < 0 := by linarith
  constructor
  · by_contra! hs
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (show s-1/25 ≤ 0 by linarith) (show s-37/325 ≤ 0 by linarith))) h
  · by_contra! hs
    exact (not_lt_of_ge (mul_nonneg (show 0 ≤ s-1/25 by linarith)
      (show 0 ≤ s-37/325 by linarith))) h

/-- A quotient with only three centered outcomes yields a pair of
    Fourier coefficients of which at least one has square ≥ 1/5. -/
theorem three_points (b r : ℝ) (hr : r^2 = 5) (hrp : 0 < r) :
    1/5 ≤ (1-(5-r)*b/2)^2 ∨ 1/5 ≤ (1-(5+r)*b/2)^2 := by
  have h : r < 5 := by nlinarith
  by_cases hb : b ≤ 2/5
  · left
    have hh : r/5 ≤ 1-(5-r)*b/2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hb)]
    nlinarith
  · right
    have hh : 1-(5+r)*b/2 ≤ -r/5 := by
      nlinarith [mul_nonneg (show 0 ≤ 5+r by linarith) (show 0 ≤ b-2/5 by linarith)]
    nlinarith

theorem one_full_line (a r : ℝ) (ha : 5*a^2 + (1-5*a)^2/4 ≤ r)
    (hr : 1/9 ≤ r) (hu : r < 37/325) :
    12/8125 < (r-1/13)^2 + 2*(10*a^2-1/13)^2 := by
  have h : 19/200 < a := by
    by_contra! he
    nlinarith [sq_nonneg (a-19/200)]
  have hj : (10*(19/200:ℝ)^2-1/13)^2 ≤ (10*a^2-1/13)^2 := by
    apply pow_le_pow_left₀ (by norm_num)
    nlinarith
  have hk : ((1/9:ℝ)-1/13)^2 ≤ (r-1/13)^2 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith
  linarith

/-- Eight distinct two-entry shift rows.  Each has two equal nonzero
    entries in modulus. Other off-axis terms are nonnegative. -/
theorem eight_rows (P : ℝ) (c : Fin 8 → ℝ)
    (h : ∀ i, 1/25 < 2*c i)
    (hb : 1/13 + (∑ i, c i ^ 2 / 2) ≤ P) : 49/625 < P := by
  have hj : (∑ _ : Fin 8, (1/5000:ℝ)) ≤ ∑ i, c i ^ 2 / 2 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [h i, sq_nonneg (c i-1/50)]
  norm_num at hj
  linarith

theorem quotient_character (r : ℂ) (hr : r ≠ 0) (he : r^2 = (r^3)⁻¹) :
    r^5 = 1 := by
  calc
    r^5 = r^2*r^3 := by ring
    _ = 1 := by rw [he, inv_mul_cancel₀ (pow_ne_zero _ hr)]

#print axioms defect
#print axioms ky_fan
#print axioms diagonal
#print axioms three_points
#print axioms one_full_line
#print axioms eight_rows
#print axioms quotient_character
end Phase04
