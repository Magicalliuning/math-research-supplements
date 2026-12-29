import Free

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryInformation
open BerryCrossing
noncomputable section

/-- A lower bound L on both means, certified by a common upper bound T on
the concentrations and a lower bound L*T on each success parameter. -/
def floorAt (T L : ℝ) (A : Arm) : Prop :=
  mass A ≤ T ∧ L*T ≤ A.1

lemma floorAt.now {T L : ℝ} {A : Arm} (ha : valid A) (h : floorAt T L A) : L ≤ mean A := by
  rcases le_total L 0 with e|e
  · exact e.trans ha.mean_pos.le
  exact (le_div_iff₀ ha.mass_pos).mpr ((mul_le_mul_of_nonneg_left h.1 e).trans h.2)

lemma next_line {T L α : ℝ} (ha : 0 ≤ α) (h : L ≤ α*T) : (L-α)*(T+1) ≤ L*T := by
  linarith

lemma floorAt.fixed {T L α : ℝ} {A : Arm} (a : floorAt T L A)
    (ha : 0 ≤ α) (h : L ≤ α*T) : floorAt (T+1) (L-α) A :=
  ⟨a.1.trans (le_add_of_nonneg_right zero_le_one), (next_line ha h).trans a.2⟩

lemma floorAt.plus {T L α : ℝ} {A : Arm} (a : floorAt T L A)
    (ha : 0 ≤ α) (h : L ≤ α*T) : floorAt (T+1) (L-α) (win A) := by
  have c := a.fixed ha h
  exact ⟨by rw [win_mass]; linarith [a.1], c.2.trans (le_add_of_nonneg_right zero_le_one)⟩

lemma floorAt.minus {T L α : ℝ} {A : Arm} (a : floorAt T L A)
    (ha : 0 ≤ α) (h : L ≤ α*T) : floorAt (T+1) (L-α) (fail A) := by
  exact ⟨by rw [fail_mass]; linarith [a.1], (a.fixed ha h).2⟩

def bill (m : ℕ) (L α : ℝ) := (m:ℝ)*L - (m:ℝ)*(m-1:ℝ)/2*α

lemma bill_step (m : ℕ) (L α : ℝ) : bill (m+1) L α = L + bill m (L-α) α := by
  unfold bill
  push_cast
  ring

lemma single_bound (m : ℕ) {A : Arm} (ha : valid A) (y L α : ℝ)
    (low : L ≤ y) (f : Arm → ℝ)
    (fw : f (win A) ≤ m*(mean (win A)+y)-bill m (L-α) α)
    (ff : f (fail A) ≤ m*(mean (fail A)+y)-bill m (L-α) α) :
    mean A+E A f ≤ ((m:ℝ)+1)*(mean A+y)-bill (m+1) L α := by
  have eq := average A ha
  rw [bill_step]
  unfold E at eq ⊢
  linarith only [low,congrArg (fun z => (m:ℝ)*z) eq,
    mul_le_mul_of_nonneg_left fw ha.mean_pos.le,
    mul_le_mul_of_nonneg_left ff (sub_nonneg.mpr ha.mean_lt.le)]

theorem value_bound (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {T L α : ℝ} (hA : floorAt T L A) (hB : floorAt T L B) (hα : 0 ≤ α)
    (h : L ≤ α*T) : V m A B ≤ m*(mean A+mean B) - bill m L α := by
  induction m generalizing A B T L with
  | zero => simp [V,OMA.S_finance_berry_two_armed_bandit.value,bill]
  | succ m ih =>
    have down : L-α ≤ α*(T+1) := by linarith
    rw [bellman m ha hb,Nat.cast_succ]
    apply max_le
    · exact single_bound m ha (mean B) L α (hB.now hb) (fun X => V m X B)
        (ih ha.win_ok hb (hA.plus hα h) (hB.fixed hα h) down)
        (ih ha.fail_ok hb (hA.minus hα h) (hB.fixed hα h) down)
    rw [add_comm (mean A) (mean B)]
    apply single_bound m hb (mean A) L α (hA.now ha) (fun Y => V m A Y)
    · rw [add_comm (mean (win B)) (mean A)]
      exact ih ha hb.win_ok (hA.fixed hα h) (hB.plus hα h) down
    rw [add_comm (mean (fail B)) (mean A)]
    exact ih ha hb.fail_ok (hA.fixed hα h) (hB.minus hα h) down

theorem estimate (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {T L α : ℝ} (hA : floorAt T L (win A)) (hB : floorAt T L B) (hα : 0 ≤ α)
    (h : L ≤ α*T) :
    gap m A B ≤ mean A - mean B + mean A*(m*mean (win A) - bill m L α) := by
  have v := value_bound m ha.win_ok hb hA hB hα h
  exact (gain_cap m ha hb).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith) ha.mean_pos.le))

end
end BerryInformation
#print axioms BerryInformation.value_bound
#print axioms BerryInformation.estimate
