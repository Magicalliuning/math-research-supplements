import External
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Bellman recursion from the OMA statement. The value of a free
-- observation is used in TommyMaHaoKun's posterior-comparison paper.
namespace BerryInformation
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

abbrev V (n : ℕ) (A B : Arm) := value n A.1 A.2 B.1 B.2
abbrev E (A : Arm) (f : Arm → ℝ) := mean A*f (win A)+(1-mean A)*f (fail A)
abbrev first (n : ℕ) (A B : Arm) := mean A + E A (fun X => V n X B)
abbrev second (n : ℕ) (A B : Arm) := mean B + E B (fun Y => V n A Y)

lemma left_eq (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    pullFirst n A.1 A.2 B.1 B.2 = first n A B := by
  have q : A.2/(A.1+A.2) = 1-mean A := by
    unfold mean mass
    have := add_pos ha.1 ha.2
    field_simp
    ring
  unfold pullFirst first E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

lemma right_eq (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) :
    pullSecond n A.1 A.2 B.1 B.2 = second n A B := by
  have q : B.2/(B.1+B.2) = 1-mean B := by
    unfold mean mass
    have := add_pos hb.1 hb.2
    field_simp
    ring
  unfold pullSecond second E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

lemma bellman (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    V (n+1) A B = max (first n A B) (second n A B) := by
  rw [← left_eq n ha B,← right_eq n A hb]
  rfl

lemma average (A : Arm) (ha : valid A) : E A mean = mean A := by
  unfold E mean mass
  simp only [win,fail]
  have := add_pos ha.1 ha.2
  rw [show A.1+1+A.2=A.1+A.2+1 by ring,show A.1+(A.2+1)=A.1+A.2+1 by ring]
  field_simp
  ring

lemma commute (A B : Arm) (f : Arm → Arm → ℝ) :
    E A (fun X => E B (fun Y => f X Y)) = E B (fun Y => E A (fun X => f X Y)) := by
  unfold E
  ring

lemma expect_le {A : Arm} (ha : valid A) {f g : Arm → ℝ}
    (h : ∀ X, valid X → f X ≤ g X) : E A f ≤ E A g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _ ha.win_ok) ha.mean_pos.le)
    (mul_le_mul_of_nonneg_left (h _ ha.fail_ok) (sub_nonneg.mpr ha.mean_lt.le))

lemma E_add (A : Arm) (f g : Arm → ℝ) :
    E A (fun X => f X + g X) = E A f + E A g := by unfold E; ring

lemma E_const (A : Arm) (r : ℝ) : E A (fun _ => r) = r := by unfold E; ring

lemma play_second (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    (n:ℝ) * mean B ≤ V n A B := by
  induction n generalizing B with
  | zero => simp [V,value]
  | succ n ih =>
    rw [bellman _ ha hb]
    refine le_trans ?_ (le_max_right _ _)
    have h := expect_le hb (f:=fun Y => (n:ℝ)*mean Y) (g:=fun Y => V n A Y)
      (fun _ hY => ih hY)
    have a := average _ hb
    unfold second E at *
    rw [Nat.cast_succ]
    linarith only [h, congrArg (fun x => (n:ℝ)*x) a]

theorem free (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    V n A B ≤ E B (fun Y => V n A Y) := by
  induction n generalizing A B with
  | zero => simp [V,value,E]
  | succ n ih =>
    rw [bellman n ha hb]
    apply max_le
    · refine le_trans ?_ (expect_le hb (f:=fun Y => first n A Y)
        (fun Y hY => by rw [bellman n ha hY]; exact le_max_left _ _))
      unfold first
      rw [E_add, E_const, ← commute A B (V n)]
      exact add_le_add le_rfl (expect_le ha (fun _ hX => ih hX hb))
    · refine le_trans ?_ (expect_le hb (f:=fun Y => second n A Y)
        (fun Y hY => by rw [bellman n ha hY]; exact le_max_right _ _))
      unfold second
      rw [E_add,average _ hb]
      exact add_le_add le_rfl (expect_le hb (fun _ hY => ih ha hY))

theorem ordered (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : V n A B ≤ V n C B := by
  induction n generalizing A B C with
  | zero => exact le_rfl
  | succ n ih =>
    have hu := (imp.mean_lt ha hc).le
    rw [bellman n ha hb,bellman n hc hb]
    apply max_le_max
    · apply add_le_add hu
      exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le hu
        (ih ha.win_ok hb hc.win_ok imp.up) (ih ha.fail_ok hb hc.fail_ok imp.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C))
    exact add_le_add le_rfl (expect_le hb (fun _ hY => ih ha hY hc imp))

theorem gain_cap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap n A B ≤ mean A-mean B + mean A*(V n (win A) B - (n:ℝ)*mean B) := by
  have order : improves (fail A) A := ⟨le_rfl,le_add_of_nonneg_right zero_le_one,
    Or.inr (lt_add_of_pos_right _ one_pos)⟩
  have small := ordered n ha.fail_ok hb ha order
  have full := free n ha hb
  have zero := play_second n ha hb
  unfold gap
  rw [left_eq n ha B,right_eq n A hb]
  change mean A + (mean A*V n (win A) B+(1-mean A)*V n (fail A) B) -
    (mean B+ E B (fun Y => V n A Y)) ≤ _
  linarith only [full,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ha.mean_lt.le),
    mul_le_mul_of_nonneg_left zero ha.mean_pos.le]

end
end BerryInformation
#print axioms BerryInformation.free
#print axioms BerryInformation.gain_cap
