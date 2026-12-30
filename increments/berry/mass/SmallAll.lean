import Small
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryAllowance (run)
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (unit_weight region)
noncomputable section

lemma separated_small (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (ht : 1 ≤ t)
    (h : 7*((k:ℝ)+1)*s ≤ 1) (low : ((k:ℝ)+1)*p ≤ 1) :
    0 ≤ gap (k+1) (prior p s) (prior p t) := by
  have ht0 : 0 < t := by linarith
  have hu := sub_pos.mpr hp1
  have pair (r : ℝ) : p*r+(1-p)*r=r := by ring
  have hm : p*s/(p*s+(1-p)*s) = p*t/(p*t+(1-p)*t) := by
    rw [pair,pair,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht0.ne']
  have hd : p*t/(p*t+(1-p)*t) = p := by
    rw [pair,mul_div_cancel_right₀ _ ht0.ne']
  apply sub_nonneg.mpr
  apply region k (p*s) ((1-p)*s) (p*t) ((1-p)*t) 1 (by positivity) (by positivity)
    (by positivity) (by positivity) hm (by norm_num) le_rfl
  · exact unit_weight k _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity) hm (by rwa [hd])
  rw [hd,pair,pair,one_mul]
  have small : s ≤ 1/7 := by nlinarith [show 0 ≤ (k:ℝ)*s by positivity]
  have L : s/(s+1) ≤ s := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have R : 1/2 ≤ t/(t+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right (show 1+k*p ≤ (2:ℝ) by linarith)
    (show 0 ≤ s/(s+1) by positivity)) (by linarith only [small,L,R])

theorem all_means (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (limit : 7*(n:ℝ)*s ≤ 1) :
    0 ≤ gap n (prior p s) (prior p t) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n with
  | zero => rw [gap_zero,prior_mean p hs,prior_mean p ht,sub_self]
  | succ k ih =>
    by_cases casesplit : t ≤ 1 ∨ 1 ≤ ((k+1:ℕ):ℝ)*p
    · have prev := ih (by push_cast at limit; linarith)
      have lose : gap k (fail (prior p t)) (prior p s) ≤ 0 := by
        have x := gap_strict k b.fail_ok a b
          ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩
        rw [gap_neg k (prior p s) (prior p t)] at x
        linarith
      have good := run_order (k+1) p s t hp hp1 hs hst limit casesplit (k+1) 1 (by decide) le_rfl
      rw [show run p t 1=win (prior p t) by rw [← run_nil p t,run_step],
        show run p s 1=win (prior p s) by rw [← run_nil p s,run_step]] at good
      apply (score_order (k+1) a b).mp
      change mean (prior p t) * score (k+1) (win (prior p t)) (prior p s) +
        (1-mean (prior p t)) * reserve (k+1) (fail (prior p t)) (prior p s) ≤
        mean (prior p s) * score (k+1) (win (prior p s)) (prior p t) +
        (1-mean (prior p s)) * reserve (k+1) (fail (prior p s)) (prior p t)
      rw [reserve_zero _ b.fail_ok a lose,prior_mean p hs,prior_mean p ht,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left good hp.le).trans (le_add_of_nonneg_right
        (mul_nonneg hu.le (reserve_nn _ _ b)))
    push Not at casesplit
    rw [Nat.cast_succ] at limit
    exact separated_small k p s t hp hp1 hs casesplit.1.le limit
      (by simpa using casesplit.2.le)

theorem small_first_mass (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (size : 7*(n:ℝ)*(a+b) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := (a,b)
  let Y : Arm := (c,d)
  have x : valid X := ⟨ha,hb⟩
  have y : valid Y := ⟨hc,hd⟩
  have prior_le : 0 ≤ gap n (prior (mean Y) (mass X)) Y := by
    rcases hm.eq_or_lt with e|e
    · change 0 ≤ gap n (prior (mean Y) (a+b)) Y
      rw [e,show c+d=mass Y from rfl,prior_self y,gap_self]
    have u := all_means n (mean Y) (mass X) (mass Y) y.mean_pos y.mean_lt x.mass_pos e size
    rwa [prior_self y] at u
  have g := weak_at_mass n (prior_ok y.mean_pos y.mean_lt x.mass_pos) y x
    (prior_mass ..) (by rw [prior_mean _ x.mass_pos]; exact he)
  exact sub_nonneg.mp (prior_le.trans g)

end
end BerryRuns
#print axioms BerryRuns.all_means
#print axioms BerryRuns.small_first_mass
