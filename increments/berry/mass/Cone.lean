import Price
import SmallAll
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
open BerryAllowance (run)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def budget (k p s t : ℝ) : Prop :=
  (5*t+7)*k*s ≤ 4 ∨ s*(p*t+1) ≤ (t-s)*(p*(1-k*s/2))

lemma afford {h k i p s t D F : ℝ}
    (hs : 0 < s) (hst : s < t) (hp : 0 < p) (hi : 1 ≤ i) (hh : 0 ≤ h) (hk : h ≤ k)
    (cost : budget k p s t)
    (low : p*(1-h*s/2) ≤ D) (fee : F ≤ 5/4*h*(p*(t-s))) (cap : (t+i)*F ≤ i*(p*t+1)) :
    s*(t+i)*F ≤ i*(t-s)*D := by
  have ht := hs.trans hst
  have dt := sub_pos.mpr hst
  have it : s*(t+i) ≤ i*(s*(t+1)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (mul_pos hs ht).le]
  have hI : 0 < i := by linarith
  have lower : p*(1-k*s/2) ≤ D := by
    linarith only [low,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs.le) hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (show 0 ≤ i*(t-s) by positivity))
  rcases cost with c | c
  · have hk0 := hh.trans hk
    have u := mul_le_mul_of_nonneg_left hk (show 0 ≤ 5/4*(p*(t-s)) by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show F ≤ 5/4*k*(p*(t-s)) by linarith only [fee,u]) (show 0 ≤ s*(t+i) by positivity))
    linarith only [mul_le_mul_of_nonneg_right it (show 0 ≤ 5/4*k*(p*(t-s)) by positivity),
      mul_le_mul_of_nonneg_right c (show 0 ≤ i*p*(t-s) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left cap hs.le,mul_le_mul_of_nonneg_left c hI.le]

lemma score_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B ≤ mean A := by
  induction n generalizing A with
  | zero => simp [score,reserve]
  | succ n ih =>
    rw [score]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left ((score_ge _ ha.fail_ok hb).trans (ih ha.fail_ok))
        (sub_nonneg.mpr ha.mean_lt.le))).trans_eq (average A ha)

lemma reserve_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ mean A := by
  cases n with
  | zero => exact ha.mean_pos.le
  | succ n => exact (score_ge _ ha hb).trans (score_mean n ha hb)

lemma fee_cap (m i : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t) (hi : 0 < i) :
    (t+i) * (reserve m (fail (run p t i)) (prior p s) -
      reserve m (fail (run p s i)) (prior p t)) ≤ i*(p*t+1) := by
  have a : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le i)
  have u := (sub_le_self (reserve m (fail (run p t i)) (prior p s))
    (reserve_nn m (fail (run p s i)) (prior_ok hp hp1 ht))).trans
    (reserve_mean _ a.fail_ok (prior_ok hp hp1 hs))
  apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (show t+(i:ℝ) ≤ mass (fail (run p t i)) by
    unfold run
    rw [fail_mass,post_mass]
    linarith) a.fail_ok.mean_pos.le)
  rw [mean,mul_div_cancel₀ _ a.fail_ok.mass_pos.ne']
  simp only [fail,run,post,Nat.cast_zero,sub_zero]
  have iu : (1:ℝ) ≤ i := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right iu (mul_pos hp ht).le]

theorem run_budget (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (limit : budget k p s t)
    (m i : ℕ) (hi : 0 < i) (hm : m ≤ k+1) :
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
    have m' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have i' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have lo := (strong_first m p s hp hp1 hs ha.fail_ok).trans (retained m ha hb active)
    have upper := price m p s t i hp hp1 hs hst hi
    have aux := afford hs hst hp i' (Nat.cast_nonneg (α:=ℝ) m) m' limit lo upper
      (fee_cap m i p s t hp hp1 hs ht hi)
    have eq := probability_shift p s t i hs ht
    have z := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hc.mean_lt.le)
    have E := congrArg (fun r => r * (score m (win (run p t i)) (prior p s) -
          reserve m (fail (run p t i)) (prior p s))) eq
    linarith only [z,E,mul_lt_mul_of_pos_left drop (show 0 < s*(t+i) by positivity)]

lemma run_to_gap (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t)
    (good : ∀ m, m ≤ n → score m (run p t 1) (prior p s) ≤ score m (run p s 1) (prior p t)) :
    0 ≤ gap n (prior p s) (prior p t) := by
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n with
  | zero => rw [gap_zero,prior_mean p hs,prior_mean p ht,sub_self]
  | succ k ih =>
    have prev := ih (fun m e => good m (by omega))
    have lose : gap k (fail (prior p t)) (prior p s) ≤ 0 := by
      have x := gap_strict k b.fail_ok a b
        ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩
      rw [gap_neg k (prior p s) (prior p t)] at x
      linarith
    have step := good (k+1) le_rfl
    rw [show run p t 1=win (prior p t) by rw [← run_nil p t,run_step],
      show run p s 1=win (prior p s) by rw [← run_nil p s,run_step]] at step
    apply (score_order (k+1) a b).mp
    conv_lhs => rw [score]
    conv_rhs => rw [score]
    rw [reserve_zero _ b.fail_ok a lose,prior_mean p hs,prior_mean p ht,
      mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left step hp.le).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ b)))

theorem budget_gap (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (lim : budget k p s t) :
    0 ≤ gap (k+1) (prior p s) (prior p t) :=
  run_to_gap (k+1) p s t hp hp1 hs (hs.trans hst)
    (fun m h => run_budget k p s t hp hp1 hs hst lim m 1 (by decide) h)

end
end BerryRuns
#print axioms BerryRuns.run_budget
#print axioms BerryRuns.budget_gap
