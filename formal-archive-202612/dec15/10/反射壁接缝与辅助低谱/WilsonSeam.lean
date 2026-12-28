import Mathlib

namespace WilsonSeam
open scoped RealInnerProductSpace

/-- Angle estimate for the two conditional ranges, with u and v the projections. -/
theorem two_ranges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x u v : H) {r : ℝ} (hr : 0 ≤ r)
    (hu : ⟪x,u⟫ = ‖u‖^2) (hv : ⟪x,v⟫ = ‖v‖^2)
    (ha : ⟪u,v⟫ ≤ r * ‖u‖ * ‖v‖) :
    (1-r) * ‖x‖^2 ≤ 2 * ‖x‖^2 - ‖u‖^2 - ‖v‖^2 := by
  have hsum : ‖u+v‖^2 ≤ (1+r)*(‖u‖^2+‖v‖^2) := by
    rw [norm_add_sq_real]
    nlinarith only [ha, mul_nonneg hr (sq_nonneg (‖u‖-‖v‖))]
  have hc := real_inner_le_norm x (u+v)
  rw [inner_add_right, hu, hv] at hc
  have hc2 := pow_le_pow_left₀ (show 0 ≤ ‖u‖^2 + ‖v‖^2 by positivity) hc 2
  rw [mul_pow] at hc2
  have hh := hc2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖x‖))
  by_cases hz : 0 < ‖u‖^2 + ‖v‖^2
  · have hb : ‖u‖^2 + ‖v‖^2 ≤ ‖x‖^2 * (1+r) := by
      apply le_of_mul_le_mul_right _ hz
      nlinarith only [hh]
    linarith
  · nlinarith only [hz, mul_nonneg hr (sq_nonneg ‖x‖), sq_nonneg ‖x‖]

theorem tensor_loss {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) :
    (k:ℝ)*(1-r)*r^k ≤ 1-r^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : 0 ≤ ((k:ℝ)+1)*(1-r)^2*r^k := by positivity
    have he := sub_nonneg.mpr hr'
    nlinarith only [ih, h, he]

theorem two_signs {p : ℝ} (h : 0 < p) (h' : p < 1) :
    (1+p^2) * (((1-p^2)/(1+p^2))^2 + (2*p/(1+p^2))^2) = 1+p^2 ∧
    0 < (2*p/(1+p^2))^2 ∧ (2*p/(1+p^2))^2 < 1 := by
  have hd : 0 < 1+p^2 := by positivity
  have hu : 2*p/(1+p^2) < 1 := by
    rw [div_lt_one hd]
    nlinarith [sq_pos_of_pos (show 0 < 1-p by linarith)]
  have hl : 0 < 2*p/(1+p^2) := by positivity
  refine ⟨?_, by positivity, by nlinarith⟩
  field_simp
  ring

/-- Separate the error of the two projected wall pairs. -/
theorem seam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v w p z : H)
    (h : ⟪p,w - v⟫ = 0) :
    |⟪u,w⟫ - ⟪u,v⟫| ≤ ‖u-p‖ * (‖w-z‖ + ‖v-z‖) := by
  rw [← inner_sub_right, show ⟪u,w-v⟫ = ⟪u-p,w-v⟫ by
      rw [inner_sub_left, h, sub_zero]]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    ‖w-v‖ = ‖(w-z)-(v-z)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖w-z‖ + ‖v-z‖ := norm_sub_le _ _

/-- Two-band test by an arbitrary finite energy vector. -/
theorem visible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x f l h : H) (hf : ‖f‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (orth : ⟪x-l,f-h⟫ = 0) (ph : ‖x-l‖ ≤ ‖x‖) :
    ⟪x,f⟫ - ‖h‖ ≤ ‖l‖ := by
  have a := (real_inner_le_norm l f).trans (mul_le_of_le_one_right (norm_nonneg l) hf)
  have b := (real_inner_le_norm (x-l) h).trans
     (mul_le_of_le_one_left (norm_nonneg h) (ph.trans hx))
  rw [inner_sub_right, inner_sub_left, inner_sub_left] at orth
  rw [inner_sub_left] at b
  linarith

#print axioms two_ranges
#print axioms tensor_loss
#print axioms two_signs
#print axioms seam
#print axioms visible
end WilsonSeam
