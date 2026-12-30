import envelopes.Finite

/-! Rates from the recurrence at an entirely rational point. -/
noncomputable section
namespace Clone2.Envelopes

theorem compare {s t : ℝ} (hs : 2 < s) (ht : s ≤ t) (n : ℕ) :
    wave n s ≤ wave n t ∧ wave (n+1) s-wave n s ≤ wave (n+1) t-wave n t := by
  induction n with
  | zero => simp [wave]; linarith
  | succ n ih =>
    have h : wave (n+1) s ≤ wave (n+1) t := by linarith [ih.1,ih.2]
    refine ⟨h,?_⟩
    rw [wave_step,wave_step]
    have hh := mul_le_mul (show s-2 ≤ t-2 by linarith) h
      (by linarith [(grows hs (n+1)).1]) (by linarith)
    linarith only [hh,ih.2]

def recurrence (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,s/2)
  | n+1 =>
    let p := recurrence s n
    (p.2,s*p.2-p.1)

theorem recurrence_spec (s : ℝ) (n : ℕ) :
    recurrence s n = (wave n s,wave (n+1) s) := by
  induction n with
  | zero => simp [recurrence,wave]
  | succ n ih => simp only [recurrence,ih,wave_step]

theorem rate {s b : ℝ} {k : ℕ} (hs : 5197/1000 ≤ s) (ht : s ≤ 5198/1000)
    (hb : 0 < b)
    (h : 2*(5198/1000+2) < 16*b*((recurrence (5197/1000) k).2-1)) :
    shift s k/16 < b := by
  have hg : 2 < s := by linarith
  have hm : 0 < amp s k - 1 := sub_pos.mpr (amp_one hg k)
  rw [recurrence_spec] at h
  have hx := mul_le_mul_of_nonneg_left
    (compare (by norm_num : (2:ℝ) < 5197/1000) hs (k+1)).1 hb.le
  simp only at h
  rw [shift,div_lt_iff₀ (by norm_num : (0:ℝ) < 16),div_lt_iff₀ hm]
  unfold amp
  linarith only [h,hx,ht]

theorem rates {s : ℝ} (hs : 5197/1000 ≤ s) (ht : s ≤ 5198/1000) :
    shift s 6/16 < 24/10^6 ∧ shift s 10/16 < 38/10^9 ∧
      shift s 16/16 < 24/10^13 ∧ shift s 18/16 < 1/10^13 := by
  refine ⟨rate hs ht (by norm_num) ?_,rate hs ht (by norm_num) ?_,
    rate hs ht (by norm_num) ?_,rate hs ht (by norm_num) ?_⟩ <;> norm_num [recurrence]

end Clone2.Envelopes
