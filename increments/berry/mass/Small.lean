import SafetyMargin
import Reduction

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryAllowance (run)
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (unit_weight region)
noncomputable section

lemma probability_shift (p s t : ℝ) (i : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (mean (run p s i)-mean (run p t i)) * (s*(t+i)) =
      (1-mean (run p s i)) * (i*(t-s)) := by
  unfold run mean
  rw [post_mass,post_mass]
  simp only [post,Nat.cast_zero,sub_zero]
  field_simp
  ring

lemma small_budget (p s t h i D M : ℝ)
    (hp : 0 < p) (hs : 0 < s) (ht : s < t) (hi : 1 ≤ i)
    (hn : 0 ≤ h) (limit : 7*h*s ≤ 1) (small : t ≤ 1)
    (lower : p*(1-h*s) ≤ D) (upper : M ≤ 3*h*(p*(t-s))) :
    s*(t+i)*M ≤ i*(t-s)*D := by
  have dt := sub_pos.mpr ht
  have it : t+i ≤ 2*i := by linarith
  have hpos := hs.trans ht
  apply le_trans (mul_le_mul_of_nonneg_left upper (show 0 ≤ s*(t+i) by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (show 0 ≤ i*(t-s) by positivity))
  linarith only [mul_le_mul_of_nonneg_right it (show 0 ≤ 3*s*h*p*(t-s) by positivity),
    mul_le_mul_of_nonneg_right limit (show 0 ≤ i*p*(t-s) by positivity)]

lemma large_budget (p s t h n i D M : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hi : 1 ≤ i) (hn : 1 ≤ n) (hh : h ≤ n)
    (limit : 7*n*s ≤ 1) (large : 1 ≤ t) (many : 1 ≤ n*p)
    (lower : p*(1-h*s) ≤ D) (upper : M ≤ 1) :
    s*(t+i)*M ≤ i*(t-s)*D := by
  have sn : n*s ≤ 1/7 := by linarith
  have su : s ≤ 1/7 := by nlinarith
  have sp : 7*s ≤ p := by
    apply le_of_mul_le_mul_left _ (show 0 < n by linarith)
    linarith only [limit,many]
  have hs' : h*s ≤ 1/7 := (mul_le_mul_of_nonneg_right hh hs.le).trans sn
  have hd : 6*s ≤ D := by
    linarith only [lower,mul_le_mul_of_nonneg_left hs' hp.le,sp]
  have ht : 0 ≤ t-s := by linarith
  have hb : t+i ≤ 6*(i*(t-s)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr large),
      mul_le_mul_of_nonneg_left su (show 0 ≤ i by linarith),hi,large]
  exact (mul_le_of_le_one_right (by positivity) upper).trans
    ((mul_le_mul_of_nonneg_left hb hs.le).trans
      (by linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ i*(t-s) by positivity)]))

theorem run_order (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (limit : 7*(n:ℝ)*s ≤ 1)
    (caseh : t ≤ 1 ∨ 1 ≤ (n:ℝ)*p) (m i : ℕ) (hi : 0 < i) (hm : m ≤ n) :
    score m (run p t i) (prior p s) ≤ score m (run p s i) (prior p t) := by
  have ht := hs.trans hst
  induction m generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
    have h := ih (i+1) (by omega) (by omega)
    rw [← run_step,← run_step] at h
    have ha : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le _)
    have hb := prior_ok hp hp1 hs
    have hc : valid (run p s i) := post_ok hp hp1 hs (Nat.zero_le _)
    have hd := prior_ok hp hp1 ht
    have ho : mean (run p t i) ≤ mean (run p s i) := post_shift hs hst.le (by simp; positivity)
    by_contra! bad
    obtain ⟨active,_,drop⟩ := step_loss ha hb hc hd ho h bad
    have m' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    have n' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have i' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have lo := (first_wins m p s hp hp1 hs ha.fail_ok).trans (retained m ha hb active)
    have up := margin_shift m p s t i hp hp1 hs hst
    have aux : s*(t+i) * (reserve m (fail (run p t i)) (prior p s) -
          reserve m (fail (run p s i)) (prior p t)) ≤
        i*(t-s) * (score m (win (run p t i)) (prior p s) -
          reserve m (fail (run p t i)) (prior p s)) := by
      by_cases z : t ≤ 1
      · exact small_budget p s t m i _ _ hp hs hst i' (by positivity)
          (by linarith only [limit,mul_le_mul_of_nonneg_right m' hs.le]) z lo up
      exact large_budget p s t m n i _ _ hp hs i' n' m' limit (le_of_not_ge z) (caseh.resolve_left z) lo
        ((sub_le_self _ (reserve_nn m _ hd)).trans ((score_ge m ha.fail_ok hb).trans
          (score_le_one m ha.fail_ok hb)))
    have eq := probability_shift p s t i hs ht
    have z := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hc.mean_lt.le)
    have E := congrArg (fun r => r * (score m (win (run p t i)) (prior p s) -
          reserve m (fail (run p t i)) (prior p s))) eq
    linarith only [z,E,mul_lt_mul_of_pos_left drop (show 0 < s*(t+i) by positivity)]

end
end BerryRuns
#print axioms BerryRuns.run_order
