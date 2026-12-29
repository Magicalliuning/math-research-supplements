import Uniform

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Order the shortfalls on an interval ending below the mass of the opponent.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (equal_actions monotone_gap swap_gap)
noncomputable section

lemma bounded_failure (k : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (ht : r+1 < c+d) (hq : p ≤ c/(c+d))
    (h : ((k:ℝ)+2)*p ≤ 1)
    (large : (1-p)*r+k ≤ c+d+2+min p (1/7)*(c+d))
    (neg : fresh (k+1) p r c d ≤ 0) :
    gap k (p*r) ((1-p)*r+1) c d ≤ 0 := by
  by_contra! g
  have hf := sub_pos.mpr hp1
  have hx : c+d+2+extra c d < (1-p)*r+k := by
    by_contra! he
    have bound := plus_two k (p*r) ((1-p)*r) c d (by positivity) (by positivity) hc hd
      he (by rw [mass,mul_div_cancel_right₀ _ hr.ne']; exact hq)
    unfold fresh at neg
    rw [max_eq_right neg,max_eq_left g.le] at bound
    exact g.not_ge bound
  have hj : (3:ℝ) < k := by
    nlinarith only [ht,hx,mul_pos hp hr,show 0 ≤ extra c d from le_min hc.le (le_max_right _ _)]
  have j : 3 < k := by exact_mod_cast hj
  have cy := seven k p r c d hp hp1 hr hc hd j ht h g
  have hpq := (le_div_iff₀ (by positivity : 0 < c+d)).mp hq
  have hu : min p (1/7) * (c+d) ≤ extra c d := by
    apply le_min
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hpq
    · apply le_trans _ (le_max_left _ _)
      refine (mul_le_mul_of_nonneg_right (min_le_right p (1/7)) (add_pos hc hd).le).trans ?_
      linarith
  linarith only [hu,hx,large]

/-- The first-arm mass is at most t. The second arm has sufficiently many
successes to remain above p even along the all-failure continuation. -/
theorem restricted (m : ℕ) (p s t c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (hc : 0 < c) (hd : 0 < d) (ht : t+1 < c+d)
    (hq : (c+d+m)*p ≤ c) (h : ((m:ℝ)+1)*p ≤ 1)
    (large : (1-p)*t+m ≤ c+d+3+min p (1/7)*(c+d)) :
    max (-fresh m p s c d) 0 ≤ max (-fresh m p t c d) 0 := by
  have hf := sub_pos.mpr hp1
  have ha : 0 ≤ min p (1/7) := le_min hp.le (by norm_num)
  induction m generalizing c d t with
  | zero =>
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ (hs.trans_le hst).ne',le_refl]
  | succ k ih =>
    rw [Nat.cast_succ] at hq h large
    rcases le_or_gt 0 (fresh (k+1) p s c d) with ge | lt
    · rw [max_eq_right (neg_nonpos.mpr ge)]
      exact le_max_right _ _
    have cmp : ∀ r ∈ Set.Icc s t, fresh (k+1) p r c d ≤ 0 →
        fresh (k+1) p r c d ≤ fresh (k+1) p s c d := by
      intro r hr neg
      have hr' := hr.2
      have low := mul_le_mul_of_nonneg_left hr' hf.le
      have hqr : p ≤ c/(c+d) := (le_div_iff₀ (by positivity)).mpr
        (by linarith [show 0 ≤ (k:ℝ)*p by positivity])
      have no := bounded_failure k p r c d hp hp1 (hs.trans_le hr.1) hc hd
        (by linarith) hqr (by linarith) (by linarith) neg
      exact compare_negative k p s r c d hp hp1 hs hr.1 hc hd (by linarith)
        (ih r (c+1) d hr.1 (by positivity) hd (by linarith) (by linarith)
          (by linarith) (by linarith))
        (ih r c (d+1) hr.1 hc (by positivity) (by linarith) (by linarith)
          (by linarith) (by linarith)) (sub_nonpos.mp no)
    rcases le_or_gt (fresh (k+1) p t c d) 0 with nonpos | pos
    · exact max_le_max_right _ (neg_le_neg (cmp t ⟨hst,le_rfl⟩ nonpos))
    obtain ⟨r,hr,e⟩ := tie_mass _ _ _ _ _ _ hs hst hc hd lt.le pos.le
    exact (lt.not_ge (e.ge.trans (cmp r hr e.le))).elim

end
end BerryShift
#print axioms BerryShift.restricted
