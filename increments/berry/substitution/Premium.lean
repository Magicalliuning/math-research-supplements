import Substitution

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryInteractions
open BerryRayArm BerryRuns BerryInformation
noncomputable section

def premium (f : Arm → Arm → ℝ) (A B : Arm) :=
  E A (fun X => f X B) - f A B

def exposure (f : Arm → Arm → ℝ) (A B : Arm) :=
  f (win A) B - f (fail A) B

def interaction (f : Arm → Arm → ℝ) (A B D : Arm) :=
  exposure f A B - exposure f A D

theorem sensitivity {f : Arm → Arm → ℝ} (sub : Substitutes f)
    {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D) (o : improves B D) :
    0 ≤ interaction f A B D ∧
    -mean A * interaction f A B D ≤ premium f A D - premium f A B ∧
    premium f A D - premium f A B ≤ (1-mean A)*interaction f A B D := by
  have low := sub _ _ _ _ ha hb ha.win_ok hd (won A) o
  have high := sub _ _ _ _ ha.fail_ok hb ha hd
    ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩ o
  unfold interaction exposure premium E
  exact ⟨by linarith only [low,high],by linarith only [high],by linarith only [low]⟩

lemma interaction_cap (n : ℕ) {A B D : Arm}
    (ha : valid A) (hb : valid B) (hd : valid D) (o : improves B D) :
    interaction (V n) A B D ≤ n*min (1/(mass A+1)) (mean D-mean B) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α:=ℝ) n)]
  have lim := V_lip n ha.fail_ok hb ha.win_ok (win_fail A)
  have diff : mean (win A)-mean (fail A) = 1/(mass A+1) := by
    rw [mean,mean,win_mass,fail_mass,← sub_div]
    simp [win,fail]
  rw [diff] at lim
  unfold interaction exposure
  apply le_min
  · exact (sub_le_self _ (sub_nonneg.mpr (ordered n ha.fail_ok hd ha.win_ok (win_fail A)))).trans lim
  rw [V_swap n (win A) B,V_swap n (win A) D,V_swap n (fail A) B,V_swap n (fail A) D]
  linarith only [V_lip n hb ha.fail_ok hd o,ordered n hb ha.win_ok hd o]

theorem observation_gap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap n A B = mean A-mean B + premium (V n) A B - premium (V n) B A := by
  rw [advantage n ha hb]
  unfold first second premium E
  dsimp only
  rw [V_swap n B A,V_swap n (win B) A,V_swap n (fail B) A]
  ring

theorem uniform_sensitivity (n : ℕ) {A B D : Arm}
    (ha : valid A) (hb : valid B) (hd : valid D) (o : improves B D) :
    let width := n*min (1/(mass A+1)) (mean D-mean B);
    -mean A * width ≤ premium (V n) A D - premium (V n) A B ∧
      premium (V n) A D - premium (V n) A B ≤ (1-mean A)*width := by
  obtain ⟨_,lo,hi⟩ := sensitivity (value_sub n) ha hb hd o
  have cap := interaction_cap n ha hb hd o
  exact ⟨(mul_le_mul_of_nonpos_left cap (neg_nonpos.mpr ha.mean_pos.le)).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr ha.mean_lt.le))⟩

end
end BerryInteractions
#print axioms BerryInteractions.observation_gap
#print axioms BerryInteractions.uniform_sensitivity
