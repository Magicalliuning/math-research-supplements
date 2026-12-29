import Runs

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The weighted comparison uses run scores, so the second arm has no
-- preceding observations for any p. The original horizon is not truncated.
namespace BerryRuns
open BerryCrossing
open BerryAllowance (run Earlier earlier_of_minimal)
open BerryShift (BadStep frontier_iff)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma run_nil (p s : ℝ) : run p s 0 = prior p s := by simp [run,prior,post]

lemma run_step (p s : ℝ) (i : ℕ) : win (run p s i) = run p s (i+1) :=
  post_win p s i 0

/-- Even the run score after a single success dominates the corresponding
failure term strictly for positive horizons when the failure term is nonzero. -/
lemma strict_gain {n : ℕ} {A B : Arm} (ha : valid A) (hb : valid B)
    (hm : 0 < reserve n (fail A) B) :
    reserve n (fail A) B < score n (win A) B := by
  cases n with
  | zero => simp [reserve] at hm
  | succ n =>
    have g := (reserve_pos n ha.fail_ok hb).mp hm
    have g' := gap_strict n ha.fail_ok hb ha.win_ok (win_fail A)
    refine lt_of_lt_of_le ?_ (score_ge (n+1) ha.win_ok hb)
    rw [reserve,reserve,max_eq_left g.le,max_eq_left (g.trans g').le]
    exact add_lt_add_of_lt_of_le g' (mul_le_mul_of_nonneg_left
      (reserve_mono n ha.fail_ok hb.win_ok ha.win_ok (win_fail A)) hb.mean_pos.le)

def Shortage (h i : ℕ) (p s t : ℝ) : Prop :=
  let A := run p t i
  let B := prior p s
  let C := run p s i
  let D := prior p t
  let M := reserve h (fail A) B
  let L := reserve h (fail C) D
  let W := score h (win A) B
  2 ≤ h ∧ 0 < i ∧ 1 < ((i:ℝ)+1)*(1-p) ∧
    p < mean (fail A) ∧ 0 < M ∧ M < W ∧
    (mean C-mean A)*(W-M) < (1-mean C)*(M-L)

lemma terminal {p s t : ℝ} {i : ℕ}
    (hs : 0 < s) (hst : s ≤ t) (hi : 1 < ((i:ℝ)+1)*(1-p)) :
    reserve 1 (fail (run p t i)) (prior p s) ≤ reserve 1 (fail (run p s i)) (prior p t) := by
  have ht := hs.trans_le hst
  simp only [reserve,gap_zero,prior_mean p ht,prior_mean p hs,mul_zero,add_zero]
  apply max_le_max_right
  refine sub_le_sub ?_ le_rfl
  unfold run
  rw [post_fail,post_fail]
  exact post_shift hs hst (by push_cast; exact hi.le)

lemma step_loss {h : ℕ} {A B C D : Arm}
    (ha : valid A) (hb : valid B) (hc : valid C) (hd : valid D)
    (ho : mean A ≤ mean C)
    (step : score h (win A) B ≤ score h (win C) D)
    (bad : score (h+1) C D < score (h+1) A B) :
    0 < reserve h (fail A) B ∧ reserve h (fail C) D < reserve h (fail A) B ∧
    (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
  rw [score,score] at bad
  have e : (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
    linarith only [bad,mul_le_mul_of_nonneg_left step hc.mean_pos.le]
  have u := mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr (score_win h ha hb))
  have cmp := sub_pos.mp (pos_of_mul_pos_right (u.trans_lt e) (sub_nonneg.mpr hc.mean_lt.le))
  have hz : 0 ≤ reserve h (fail C) D := by
    -- The sign follows from positivity of the second assignment.
    exact reserve_nn _ _ hd
  exact ⟨hz.trans_lt cmp,cmp,e⟩

theorem trace {p s t : ℝ} {n : ℕ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (early : Earlier n) (m i : ℕ)
    (eq : m+i=n+1)
    (bad : score m (run p s i) (prior p t) < score m (run p t i) (prior p s)) :
    ∃ h l : ℕ, h+l=n ∧ Shortage h l p s t := by
  have ht := hs.trans_le hst
  have hv := sub_pos.mpr hp'
  induction m generalizing i with
  | zero => simp [score] at bad
  | succ m ih =>
    rcases lt_or_ge (score m (win (run p s i)) (prior p t))
        (score m (win (run p t i)) (prior p s)) with cont | stop
    · rw [run_step,run_step] at cont
      exact ih (i+1) (by omega) cont
    have ha : valid (run p t i) := post_ok hp hp' ht (Nat.zero_le _)
    have hb := prior_ok hp hp' hs
    have hc : valid (run p s i) := post_ok hp hp' hs (Nat.zero_le _)
    have hd := prior_ok hp hp' ht
    have ho : mean (run p t i) ≤ mean (run p s i) :=
      post_shift hs hst (by simp; positivity)
    obtain ⟨hpos,hlt,drop⟩ := step_loss ha hb hc hd ho stop bad
    have mw := strict_gain ha hb hpos
    suffices w : 0 < i ∧ 1 < ((i:ℝ)+1)*(1-p) ∧ p < mean (fail (run p t i)) by
      have mh : 2 ≤ m := by
        rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | le
        · simp [reserve] at hpos
        · exact (hlt.not_ge (terminal hs hst w.2.1)).elim
        exact le
      exact ⟨m,i,by omega,mh,w.1,w.2.1,w.2.2,hpos,mw,drop⟩
    cases m with
    | zero => simp [reserve] at hpos
    | succ k =>
      have g := (reserve_pos k ha.fail_ok hb).mp hpos
      rw [← run_nil p s] at g
      obtain ⟨hm,hq,hi⟩ := BerryAllowance.after_failure hp hp' hs hst early (by omega) g
      rw [run_nil p s,prior_mean p hs] at hm
      exact ⟨hi,by simpa using hq,hm⟩

theorem solo (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (early : Earlier n)
    (bad : gap n (prior p s) (prior p t) < 0) :
    ∃ h i : ℕ, h+i=n ∧ Shortage h i p s t := by
  have ht := hs.trans_le hst
  have lose := lt_of_not_ge (fun ge =>
    bad.not_ge ((score_order n (prior_ok hp hp' hs) (prior_ok hp hp' ht)).mp ge))
  apply trace hp hp' hs hst early (n+1) 0 (by omega)
  rwa [run_nil,run_nil]

end
end BerryRuns
#print axioms BerryRuns.solo
