import depth.Gap

noncomputable section
namespace Clone2.Depth
open Clone2.Physical Clone2.Hankel Clone2.Envelopes
variable {s : ℝ} {m : ℕ}

theorem allowance_lt {a : ℝ} (hl : 5197/1000 ≤ s) (hr : s ≤ 5198/1000)
    (ha : 0 < a)
    (hc : (5198/1000+1)*(5198/1000+2) <
      a * 16 * ((2*(5197/1000)+3) * ((recurrence (5197/1000) m).2 ^ 2 - 1))) :
    allowance s m / 16 < a := by
  have hs : 2 < s := by linarith
  have hp := power_pos hs m
  have h0 := power_pos (by norm_num : (2:ℝ) < 5197/1000) m
  rw [recurrence_spec] at hc
  have hu : power (5197/1000) m ≤ power s m :=
    sub_le_sub (pow_le_pow_left₀
      (by linarith [amp_one (by norm_num : (2:ℝ) < 5197/1000) m] : 0 ≤ amp (5197/1000) m)
      (compare (by norm_num : (2:ℝ) < 5197/1000) hl (m+1)).1 2) le_rfl
  rw [allowance,div_lt_iff₀ (by norm_num : (0:ℝ)<16),
    div_lt_iff₀ (mul_pos (by linarith : 0 < 2*s+3) hp)]
  have h1 : (s+1)*(s+2) ≤ (5198/1000+1)*(5198/1000+2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hc
    (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hu h0.le (by linarith))
      (by positivity)))

theorem concrete (hl : 5197/1000 ≤ s) (hr : s ≤ 5198/1000) :
    allowance s 2 / 16 < 536/10^7 ∧
    allowance s 3 / 16 < 215/10^8 ∧
    allowance s 7 / 16 < 56/10^13 ∧
    allowance s 9 / 16 < 9/10^15 := by
  refine ⟨allowance_lt hl hr (by norm_num) ?_,allowance_lt hl hr (by norm_num) ?_,
    allowance_lt hl hr (by norm_num) ?_,allowance_lt hl hr (by norm_num) ?_⟩ <;>
    norm_num [recurrence]

theorem detect (hs : 2 < s) (hg : (4+s+allowance s m)/16 < omega2) :
    ∃ z ∈ PhysPairs s, (lower s (m+1) z).det < 0 := by
  by_contra! h
  exact hg.not_ge (gap hs (m:=m) h)

theorem four_by_four (hl : 5197/1000 ≤ s) (hr : s ≤ 5198/1000)
    (hg : (4+s)/16 + 536/10^7 ≤ omega2) :
    ∃ z ∈ PhysPairs s, (lower s 3 z).det < 0 :=
  detect (m:=2) (by linarith) (by linarith only [hg,(concrete hl hr).1])

end Clone2.Depth
