import AllowanceTest

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The Bellman gap and its exchange and strict monotonicity lemmas are from
-- @TommyMaHaoKun (see the pinned source in prepare.py).
-- Motivated by first-failure decompositions in that work and LTS note 3251680.
namespace BerryRuns
open BerryCrossing
noncomputable section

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
    have e := gap_strict n hb ha hb.win_ok (won B)
    rw [gap_neg n A B,gap_neg n A (win B)] at e
    linarith
  have hw := h'.trans (gap_strict n ha hb ha.win_ok (won A))
  have hf := gap_strict n hb.fail_ok ha hb.win_ok (win_fail B)
  have hn : gap n (win B) A < 0 := by rw [gap_neg]; exact neg_neg_of_pos h
  rw [step n ha hb]
  unfold bonus mix
  rw [max_eq_right hn.le,max_eq_right (hf.trans hn).le,mul_zero,mul_zero,add_zero,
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
    exact add_le_add (max_le_max_right _ (gap_strict n ha hb hc imp).le)
      (mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le)

lemma score_win (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n (fail A) B ≤ score n (win A) B :=
  (reserve_mono n ha.fail_ok hb ha.win_ok (win_fail A)).trans (score_ge n ha.win_ok hb)

theorem score_update (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B = mean A * score n (win A) B +
      (1-mean A) * max (score n (fail A) B - score n B (fail A)) 0 := by
  rw [score,clipped n ha.fail_ok hb]

end
end BerryRuns
#print axioms BerryRuns.core_swap
#print axioms BerryRuns.score_order
#print axioms BerryRuns.clipped
#print axioms BerryRuns.score_update
