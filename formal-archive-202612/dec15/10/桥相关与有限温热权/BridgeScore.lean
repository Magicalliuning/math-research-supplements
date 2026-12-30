import Mathlib
namespace BridgeScore

theorem score_cost {f d b M : ℝ} (hf : 0 < f) (hd : 0 ≤ d)
    (hb : 0 < b) (hm : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ b → t*d ≤ f + t^2*M/2) :
    d^2 / f ≤ 2*M + 4*f/b^2 := by
  rcases le_or_gt (b*d) (2*f) with hl|hl
  · have q := pow_le_pow_left₀ (mul_nonneg hb.le hd) hl 2
    have h1 : d^2/f ≤ 4*f/b^2 := by
      rw [div_le_div_iff₀ hf (sq_pos_of_pos hb)]
      apply le_of_mul_le_mul_left _ hf
      nlinarith only [mul_le_mul_of_nonneg_left q hf.le]
    linarith
  · have hp : 0 < d := by
      by_contra! hu
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hu]
    have q := h (2*f/d) (by positivity) ((div_le_iff₀ hp).mpr hl.le)
    field_simp at q
    have h1 : d^2 / f ≤ 2*M := by
      rw [div_le_iff₀ hf]
      nlinarith
    exact h1.trans (le_add_of_nonneg_right (by positivity))

theorem shift_distance (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*(‖x-1‖^2+‖y-1‖^2) := by
  have h : ‖x-y‖ ≤ ‖x-1‖+‖y-1‖ := by
    simpa [norm_sub_rev (1 : ℂ) y] using norm_sub_le_norm_sub_add_norm_sub x 1 y
  nlinarith [pow_le_pow_left₀ (norm_nonneg (x-y)) h 2, sq_nonneg (‖x-1‖-‖y-1‖)]

theorem trace_tail {T p c a z : ℝ} (hT : p < T)
    (h : a ≥ (z + c*T)/(T-p)) :
    z-(T-p)*a ≤ -c*T := by
  have h' := (div_le_iff₀ (sub_pos.mpr hT)).mp h
  linarith

#print axioms score_cost
#print axioms shift_distance
#print axioms trace_tail
end BridgeScore
