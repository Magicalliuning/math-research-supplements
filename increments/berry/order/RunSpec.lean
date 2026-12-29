import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Companion: https://github.com/Magicalliuning/math-research-supplements/blob/9cd82895984b063f4f5b082332481278709dc1c2/increments/berry/runs.md
-- Uses R3 exchange and monotonicity by @JasonZhu314 after @TommyMaHaoKun.
-- First-failure motivation: @JasonZhu314's parent note 3251680.

namespace OMA.P_finance_berry_two_armed_bandit_R3_H2_R2_H1
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap symmetric_exchange)
noncomputable section

abbrev Arm := ℝ × ℝ
def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
def mean (A : Arm) : ℝ := A.1/(A.1+A.2)
def win (A : Arm) : Arm := (A.1+1,A.2)
def fail (A : Arm) : Arm := (A.1,A.2+1)
def gap (k : ℕ) (A B : Arm) : ℝ :=
  pullFirst k A.1 A.2 B.1 B.2 - pullSecond k A.1 A.2 B.1 B.2
def mix (x a b : ℝ) := x*a + (1-x)*b
def bonus (k : ℕ) (A B : Arm) :=
  mix (mean A) (max (gap k (win A) B) 0) (max (gap k (fail A) B) 0)
def improves (A B : Arm) : Prop := A.1 ≤ B.1 ∧ B.2 ≤ A.2

lemma valid.mean_pos {A : Arm} (ha : valid A) : 0 < mean A :=
  div_pos ha.1 (add_pos ha.1 ha.2)
lemma valid.mean_lt {A : Arm} (ha : valid A) : mean A < 1 :=
  (div_lt_one (add_pos ha.1 ha.2)).mpr (lt_add_of_pos_right _ ha.2)
lemma valid.win_ok {A : Arm} (ha : valid A) : valid (win A) :=
  ⟨add_pos ha.1 one_pos,ha.2⟩
lemma valid.fail_ok {A : Arm} (ha : valid A) : valid (fail A) :=
  ⟨ha.1,add_pos ha.2 one_pos⟩
lemma won (A : Arm) : improves A (win A) := ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
lemma win_fail (A : Arm) : improves (fail A) (win A) :=
  ⟨le_add_of_nonneg_right zero_le_one,le_add_of_nonneg_right zero_le_one⟩

lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B :=
  swap_gap n B.1 B.2 A.1 A.2
lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap,mean,pullFirst,pullSecond,value]
lemma ordered (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : gap n A B ≤ gap n C B :=
  monotone_gap n _ _ _ _ _ _ ha.1 hc.2 hb.1 hb.2 imp.1 imp.2
lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n+1) A B = bonus n A B - bonus n B A :=
  symmetric_exchange n A.1 A.2 B.1 B.2 (add_pos ha.1 ha.2) (add_pos hb.1 hb.2)

/-- Total clipped advantage against successive successes of the opponent.
The horizon N counts all pulls, including the initial decision. -/
def reserve : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => max (gap n A B) 0 + mean B * reserve n A (win B)

/-- Comparison by playing through a run of successes. -/
def score : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 1
  | n+1, A, B => mean A * score n (win A) B + (1-mean A) * reserve n (fail A) B

/-- The part of the score that is common to both assignments. -/
def core (n : ℕ) (A B : Arm) : ℝ := score n A B - reserve n A B

lemma stay (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < gap n A (win B)) : 0 < gap (n+1) A B := by
  have h' : 0 < gap n A B := by
    have e := ordered n hb ha hb.win_ok (won B)
    rw [gap_neg n A B,gap_neg n A (win B)] at e
    linarith
  have hw := h'.trans_le (ordered n ha hb ha.win_ok (won A))
  have hf := ordered n hb.fail_ok ha hb.win_ok (win_fail B)
  have hn : gap n (win B) A < 0 := by rw [gap_neg]; exact neg_neg_of_pos h
  rw [step n ha hb]
  unfold bonus mix
  rw [max_eq_right hn.le,max_eq_right (hf.trans_lt hn).le,mul_zero,mul_zero,add_zero,
    sub_zero,max_eq_left hw.le]
  exact add_pos_of_pos_of_nonneg (mul_pos ha.mean_pos hw)
    (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (le_max_right _ _))

lemma reserve_nn (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) : 0 ≤ reserve n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    exact add_nonneg (le_max_right _ _) (mul_nonneg hb.mean_pos.le (ih hb.win_ok))

lemma score_nn (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) : 0 ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    exact add_nonneg (mul_nonneg ha.mean_pos.le (ih ha.win_ok))
      (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn _ _ hb))

theorem reserve_pos (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    0 < reserve (n+1) A B ↔ 0 < gap n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    constructor
    · intro hg
      by_contra! hle
      have hw : reserve (n+1) A (win B) ≤ 0 :=
        le_of_not_gt (fun h => hle.not_gt (stay n ha hb ((ih hb.win_ok).mp h)))
      rw [max_eq_right hle,zero_add] at hg
      exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos hb.mean_pos.le hw)
    intro h
    exact add_pos_of_pos_of_nonneg (h.trans_le (le_max_left _ _))
      (mul_nonneg hb.mean_pos.le (reserve_nn _ _ hb.win_ok))

lemma core_rec (n : ℕ) (A B : Arm) :
    core (n+2) A B = bonus n A B - max (gap (n+1) A B) 0 +
      mean B * core (n+1) A (win B) + mean A * core (n+1) (win A) B -
      mean A * mean B * core n (win A) (win B) := by
  unfold core bonus mix
  simp only [score,reserve]
  ring

lemma core_swap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    core n A B = core n B A := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    match n with
    | 0 => simp [core,score,reserve]
    | 1 =>
      simp only [core,score,reserve,gap_zero,mul_one,mul_zero,add_zero]
      rcases le_total (mean A) (mean B) with e|e
      · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
      rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e)]; ring
    | n+2 =>
      rw [core_rec n A B,core_rec n B A,
        ih (n+1) (by omega) ha hb.win_ok,ih (n+1) (by omega) ha.win_ok hb,
        ih n (by omega) ha.win_ok hb.win_ok, gap_neg (n+1) A B]
      have ex := step n ha hb
      rcases le_total 0 (gap (n+1) A B) with e|e
      · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)]
        linarith only [ex]
      rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)]
      linarith only [ex]

lemma score_diff (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B - score n B A = reserve n A B - reserve n B A := by
  have h := core_swap n ha hb
  unfold core at h
  linarith

lemma reserve_zero (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : gap n A B ≤ 0) : reserve (n+1) A B = 0 :=
  le_antisymm (le_of_not_gt (fun e => h.not_gt ((reserve_pos n ha hb).mp e))) (reserve_nn _ _ hb)

theorem score_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) B A ≤ score (n+1) A B ↔ 0 ≤ gap n A B := by
  rw [← sub_nonneg, score_diff _ ha hb]
  constructor
  · intro h
    by_contra! neg
    have hrev := (reserve_pos n hb ha).mpr (by rw [gap_neg]; exact neg_pos.mpr neg)
    rw [reserve_zero n ha hb neg.le] at h
    linarith
  intro h
  rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h), sub_zero]
  exact reserve_nn _ _ hb

theorem clipped (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B = max (score n A B - score n B A) 0 := by
  rw [score_diff n ha hb]
  cases n with
  | zero => simp [reserve]
  | succ n =>
    rcases le_total (gap n A B) 0 with h | h
    · rw [reserve_zero n ha hb h,max_eq_right (by linarith [reserve_nn (n+1) B ha])]
    rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h),sub_zero,
      max_eq_left (reserve_nn _ _ hb)]

lemma score_ge (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ score n A B := by
  rw [clipped n ha hb]
  exact max_le (sub_le_self _ (score_nn n hb ha)) (score_nn n ha hb)

lemma reserve_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : reserve n A B ≤ reserve n C B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve,reserve]
    exact add_le_add (max_le_max_right _ (ordered n ha hb hc imp))
      (mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le)

lemma score_win (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n (fail A) B ≤ score n (win A) B :=
  (reserve_mono n ha.fail_ok hb ha.win_ok (win_fail A)).trans (score_ge n ha.win_ok hb)

theorem score_update (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B = mean A * score n (win A) B +
      (1-mean A) * max (score n (fail A) B - score n B (fail A)) 0 := by
  rw [score,clipped n ha.fail_ok hb]

theorem representation : OMA.R_finance_berry_two_armed_bandit_R3_H2_R2.H1 := by
  refine ⟨fun n a b c d => score n (a,b) (c,d), ?_, ?_, ?_, ?_⟩
  · intro a b c d _ _ _ _
    rfl
  · intro n a b c d ha hb hc hd
    exact score_update n (show valid (a,b) from ⟨ha,hb⟩) (show valid (c,d) from ⟨hc,hd⟩)
  · intro n a b c d ha hb hc hd
    exact (score_order n (show valid (a,b) from ⟨ha,hb⟩)
      (show valid (c,d) from ⟨hc,hd⟩)).trans sub_nonneg
  · intro n a b c d ha hb hc hd
    have u : valid (a,b) := ⟨ha,hb⟩
    have v : valid (c,d) := ⟨hc,hd⟩
    have h := score_win n u v
    rw [clipped n u.fail_ok v] at h
    exact h

end
end OMA.P_finance_berry_two_armed_bandit_R3_H2_R2_H1

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R2.H1 :=
  OMA.P_finance_berry_two_armed_bandit_R3_H2_R2_H1.representation
