import SafetyMargin

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
noncomputable section

/-- An improved opponent lowers the run score as well as its clipped advantage. -/
theorem opponent (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (imp : improves B D) :
    score n A D ≤ score n A B ∧ reserve n A D ≤ reserve n A B := by
  induction n generalizing A with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have s : score (n+1) A D ≤ score (n+1) A B := by
      rw [score,score]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok).1 ha.mean_pos.le)
        (mul_le_mul_of_nonneg_left (ih ha.fail_ok).2 (sub_nonneg.mpr ha.mean_lt.le))
    refine ⟨s,?_⟩
    rw [clipped _ ha hd,clipped _ ha hb]
    exact max_le_max (sub_le_sub s (score_mono _ hb ha hd imp)) le_rfl

lemma prior_order {p q s : ℝ} (hs : 0 < s) (h : p < q) :
    improves (prior p s) (prior q s) := by
  have d := mul_lt_mul_of_pos_right h hs
  exact ⟨d.le,by change (1-q)*s ≤ (1-p)*s;linarith only [d],Or.inl d⟩

lemma slopes (n : ℕ) {p q s : ℝ} (hp : 0 < p) (hq : q < 1)
    (hs : 0 < s) (h : p ≤ q) {B : Arm} (hb : valid B) :
    V n (prior q s) B - V n (prior p s) B ≤
      commit n (prior q s) B - commit n (prior p s) B := by
  rcases h.eq_or_lt with e|lt
  · simp [e]
  have a := prior_ok hp (lt.trans hq) hs
  have b := prior_ok (hp.trans lt) hq hs
  have w := (opponent n hb a b (prior_order hs lt)).2
  rw [regret _ b hb,regret _ a hb] at w
  linarith only [w]

end
end BerryRuns
#print axioms BerryRuns.opponent
#print axioms BerryRuns.slopes
