import Reversal

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange swap_gap)
noncomputable section

abbrev mu (a b : ℝ) := a/(a+b)
abbrev mix (a b : ℝ) := a*b/((a+b)*(a+b+1))

def oracle (a b c d : ℝ) : ℝ :=
  mu a b * mu d c - mix a b * mix c d

lemma mix_cap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ mix a b ∧ mix a b ≤ mu a b ∧ mix a b ≤ mu b a := by
  unfold mix mu
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp; linarith
  · rw [add_comm b a]; field_simp; linarith

lemma oracle_pos (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ oracle a b c d := by
  exact sub_nonneg.mpr (mul_le_mul (mix_cap _ _ ha hb).2.1 (mix_cap _ _ hc hd).2.2
    (mix_cap _ _ hc hd).1 (by unfold mu; positivity))

lemma oracle_swap (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    oracle a b c d - oracle c d a b = mu a b - mu c d := by
  unfold oracle
  rw [mul_comm (mix c d) (mix a b)]
  have huh : mu b a = 1-mu a b := by unfold mu; rw [add_comm b a]; field_simp; ring
  have hv : mu d c = 1-mu c d := by unfold mu; rw [add_comm d c]; field_simp; ring
  rw [huh,hv]; ring

lemma avg_mean (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*mu (a+1) b + b/(a+b)*mu a (b+1) = mu a b := by
  unfold mu
  rw [show a+1+b = a+(b+1) by ring]
  field_simp
  ring

lemma avg_mix (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*mix (a+1) b + b/(a+b)*mix a (b+1) = mix a b := by
  unfold mix
  rw [show a+1+b = a+b+1 by ring,show a+(b+1) = a+b+1 by ring]
  field_simp
  ring

lemma avg_oracle (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*oracle (a+1) b c d + b/(a+b)*oracle a (b+1) c d = oracle a b c d := by
  unfold oracle
  linear_combination (mu d c) * (avg_mean a b ha hb) - (mix c d) * (avg_mix a b ha hb)

theorem ceiling (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (gap n a b c d) 0 ≤ oracle a b c d := by
  induction n generalizing a b with
  | zero =>
    refine max_le ?_ (oracle_pos a b c d ha hb hc hd)
    simp only [gap,pullFirst,pullSecond,value,add_zero,mul_one,mul_zero]
    change mu a b - mu c d ≤ _
    rw [← oracle_swap _ _ _ _ ha hb hc hd]
    exact sub_le_self _ (oracle_pos _ _ _ _ hc hd ha hb)
  | succ n ih =>
    refine max_le ?_ (oracle_pos a b c d ha hb hc hd)
    unfold gap
    rw [exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    refine le_trans (sub_le_self _ (by positivity)) ?_
    rw [← avg_oracle _ _ _ _ ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ (by positivity) hb) (by positivity))
      (mul_le_mul_of_nonneg_left (ih _ _ ha (by positivity)) (by positivity))

theorem loss (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    mu a b - mu c d - n*oracle c d a b ≤ gap n a b c d := by
  induction n generalizing a b with
  | zero => simp [gap,mu,pullFirst,pullSecond,value]
  | succ n ih =>
    unfold gap
    rw [exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    rw [swap_gap n a b (c+1) d,swap_gap n a b c (d+1),neg_neg,neg_neg]
    have hl := add_le_add
      (mul_le_mul_of_nonneg_left
        ((ih (a+1) b (by positivity) hb).trans (le_max_left _ 0)) (show 0 ≤ a/(a+b) by positivity))
      (mul_le_mul_of_nonneg_left
        ((ih a (b+1) ha (by positivity)).trans (le_max_left _ 0)) (show 0 ≤ b/(a+b) by positivity))
    have hr := add_le_add
      (mul_le_mul_of_nonneg_left (ceiling n (c+1) d a b (by positivity) hd ha hb)
        (show 0 ≤ c/(c+d) by positivity))
      (mul_le_mul_of_nonneg_left (ceiling n c (d+1) a b hc (by positivity) ha hb)
        (show 0 ≤ d/(c+d) by positivity))
    rw [avg_oracle _ _ _ _ hc hd] at hr
    refine le_trans (le_of_eq ?_) (sub_le_sub hl hr)
    rw [Nat.cast_succ]
    have ua : a/(a+b) + b/(a+b) = 1 := by field_simp
    have ho : a/(a+b)*oracle c d (a+1) b + b/(a+b)*oracle c d a (b+1) = oracle c d a b := by
      linear_combination avg_oracle a b c d ha hb - avg_mean a b ha hb +
        (mu c d)*ua - (a/(a+b))*(oracle_swap (a+1) b c d (by positivity) hb hc hd) -
        (b/(a+b))*(oracle_swap a (b+1) c d ha (by positivity) hc hd) + oracle_swap a b c d ha hb hc hd
    linear_combination -avg_mean a b ha hb + (mu c d)*ua + (n:ℝ)*ho

theorem improved_cost (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 0 < gap n a b c d) :
    b*(c/d)+n*a*b*c/((a+b+1)*(c+d+1)) < ((n:ℝ)+1)*a := by
  unfold gap at h
  rw [swap_gap] at h
  have hl := (loss n c d a b hc hd ha hb).trans_lt (neg_pos.mp h)
  unfold oracle mix mu at hl
  rw [add_comm d c] at hl
  field_simp at hl ⊢
  linarith only [hl]

end
end BerryShift
#print axioms BerryShift.ceiling
#print axioms BerryShift.loss
#print axioms BerryShift.improved_cost
