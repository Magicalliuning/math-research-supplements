import Runs
import Free
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The value Lipschitz estimate is also in the posterior-comparisons paper
-- of TommyMaHaoKun. Here the two recursions are compared in centered units.
namespace BerryRuns
open BerryCrossing
open BerryInformation
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma V_swap (n : ℕ) (A B : Arm) : V n A B = V n B A :=
  OMA.R_finance_berry_two_armed_bandit_R3.swap_value n A.1 A.2 B.1 B.2

lemma score_le_one (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B ≤ 1 := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    have h := ih ha.win_ok
    have g := (score_ge n ha.fail_ok hb).trans (ih ha.fail_ok)
    linarith only [mul_le_mul_of_nonneg_left h ha.mean_pos.le,
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ha.mean_lt.le)]

/-- Value if arm A is required until its first failure (or exhaustion).
The remaining horizon is then played optimally. -/
def commit : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => mean A*(1+commit n (win A) B) +
      (1-mean A)*V n (fail A) B

theorem regret (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n B A = V n A B - commit n A B := by
  induction n generalizing A with
  | zero => simp [reserve,V,value,commit]
  | succ n ih =>
    rw [reserve,commit,bellman n ha hb, gap_neg n A B,ih ha.win_ok]
    have e : gap n A B = first n A B-second n A B := by
      unfold gap
      rw [left_eq n ha B,right_eq n A hb]
    rw [e]
    have rem : max (first n A B) (second n A B) =
        first n A B + max (-(first n A B-second n A B)) 0 := by
      rcases le_total (first n A B) (second n A B) with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))];ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),add_zero]
    rw [rem]
    unfold first E
    ring

lemma commit_bounds (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    commit n A B ≤ V n A B ∧ V n A B ≤ 1+commit n A B := by
  have low := reserve_nn n B ha
  have high := (score_ge n hb ha).trans (score_le_one n hb ha)
  rw [regret n ha hb] at low high
  exact ⟨by linarith,by linarith⟩

lemma passive_order (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (h : improves B D) : commit n A B ≤ commit n A D := by
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit,V_swap n (fail A) B,V_swap n (fail A) D]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih ha.win_ok)) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left (ordered n hb ha.fail_ok hd h) (sub_nonneg.mpr ha.mean_lt.le))

lemma active_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n A B ≤ commit n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit]
    have pair := ordered n hc.fail_ok hb hc.win_ok (win_fail C)
    exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (add_le_add le_rfl (ih ha.win_ok hc.win_ok h.up))
      (ordered n ha.fail_ok hb hc.fail_ok h.down)
      (pair.trans (commit_bounds n hc.win_ok hb).2)

def slack (n : ℕ) (A B : Arm) : ℝ := V n A B - n*mean A
def kept (n : ℕ) (A B : Arm) : ℝ := commit n A B - n*mean A

lemma slack_step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    slack (n+1) A B = max (E A (fun X => slack n X B))
      (mean B-mean A + E B (fun Y => slack n A Y)) := by
  unfold slack
  rw [bellman n ha hb,← max_sub_sub_right,Nat.cast_succ]
  have e := average A ha
  unfold first second E at *
  congr 1
  · linear_combination (n:ℝ)*e
  ring

lemma kept_step (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    kept (n+1) A B = mean A * kept n (win A) B + (1-mean A)*slack n (fail A) B := by
  unfold kept slack
  rw [commit,Nat.cast_succ]
  have e := average A ha
  unfold E at e
  linear_combination (n:ℝ)*e

lemma decreasing_mix {p q u v w z : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hpq : p ≤ q)
    (h₁ : w ≤ u) (h₂ : z ≤ v) (h₃ : w ≤ z) :
    q*w+(1-q)*z ≤ p*u+(1-p)*v := by
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h₃)]

lemma slack_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : slack n C B ≤ slack n A B := by
  induction n generalizing A B C with
  | zero => simp [slack,V,value]
  | succ n ih =>
    rw [slack_step n ha hb,slack_step n hc hb]
    have hm := (h.mean_lt ha hc).le
    exact max_le_max
      (decreasing_mix ha.mean_pos.le ha.mean_lt.le hm
        (ih ha.win_ok hb hc.win_ok h.up) (ih ha.fail_ok hb hc.fail_ok h.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C)))
      (add_le_add (sub_le_sub le_rfl hm) (expect_le hb (fun _ hy => ih ha hy hc h)))

lemma kept_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : kept n C B ≤ kept n A B := by
  induction n generalizing A C with
  | zero => simp [kept,commit]
  | succ n ih =>
    rw [kept_step n ha,kept_step n hc]
    refine decreasing_mix ha.mean_pos.le ha.mean_lt.le (h.mean_lt ha hc).le
      (ih ha.win_ok hc.win_ok h.up) (slack_order n ha.fail_ok hb hc.fail_ok h.down) ?_
    apply le_trans _ (slack_order n hc.fail_ok hb hc.win_ok (win_fail C))
    exact sub_le_sub (commit_bounds n hc.win_ok hb).1 le_rfl

lemma V_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : V n C B - V n A B ≤ n*(mean C-mean A) := by
  have e := slack_order n ha hb hc h
  unfold slack at e
  linarith only [e]

lemma commit_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n C B - commit n A B ≤ n*(mean C-mean A) := by
  have e := kept_order n ha hb hc h
  unfold kept at e
  linarith only [e]

end
end BerryRuns
#print axioms BerryRuns.regret
#print axioms BerryRuns.V_lip
#print axioms BerryRuns.commit_lip
