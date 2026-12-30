import RayProof

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Symmetric exchange and order from @JasonZhu314 and @TommyMaHaoKun.
namespace BerryInteractions
open BerryRayArm BerryRuns BerryInformation
noncomputable section

/-- Increasing the quality of one arm cannot increase the marginal value
of improving the other. A single coordinate may stay fixed. -/
def Substitutes (f : Arm → Arm → ℝ) : Prop :=
  ∀ (A B C D : Arm), valid A → valid B → valid C → valid D →
    improves A C → improves B D →
    f C D - f C B ≤ f A D - f A B

lemma Substitutes.flip {f : Arm → Arm → ℝ} (h : Substitutes f) :
    Substitutes (fun X Y => f Y X) := by
  intro A B C D ha hb hc hd h₁ h₂
  linarith only [h _ _ _ _ hb ha hd hc h₂ h₁]

lemma mix_loss {x z p q u v : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (order : x ≤ z)
    (pp : u ≤ p) (qq : v ≤ q) (s : u ≤ v) :
    z*u+(1-z)*v ≤ x*p+(1-x)*q := by
  exact decreasing_mix hx hx' order pp qq s

/-- The success continuation may be more restrictive than the failure
continuation, as long as the opponent's increments are no larger there. -/
lemma branch {f g : Arm → Arm → ℝ} (h : Substitutes f) (k : Substitutes g)
    (cross : ∀ {A B D : Arm}, valid A → valid B → valid D → improves B D →
      f A D - f A B ≤ g A D - g A B) :
    Substitutes (fun A B => mean A*(1+f (win A) B)+(1-mean A)*g (fail A) B) := by
  intro A B C D ha hb hc hd o l
  have p := h _ _ _ _ ha.win_ok hb hc.win_ok hd o.up l
  have q := k _ _ _ _ ha.fail_ok hb hc.fail_ok hd o.down l
  have m := (cross hc.win_ok hb hd l).trans (k _ _ _ _ hc.fail_ok hb hc.win_ok hd (win_fail C) l)
  have w := mix_loss ha.mean_pos.le ha.mean_lt.le (o.mean_lt ha hc).le p q m
  linarith only [w]

lemma first_sub (n : ℕ) (h : Substitutes (V n)) : Substitutes (first n) := by
  intro A B C D ha hb hc hd o l
  have b := branch h h (fun _ _ _ _ => le_rfl) _ _ _ _ ha hb hc hd o l
  unfold first E
  linarith only [b]

lemma second_sub (n : ℕ) (h : Substitutes (V n)) : Substitutes (second n) := by
  intro A B C D ha hb hc hd o l
  have b := Substitutes.flip (first_sub n h) _ _ _ _ ha hb hc hd o l
  unfold first E at b
  unfold second E
  dsimp only
  rw [V_swap n A (win D),V_swap n A (fail D),V_swap n A (win B),V_swap n A (fail B),
    V_swap n C (win D),V_swap n C (fail D),V_swap n C (win B),V_swap n C (fail B)]
  exact b

lemma advantage (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap n A B = first n A B - second n A B := by
  unfold gap
  rw [left_eq n ha B,right_eq n A hb]

theorem value_sub (n : ℕ) : Substitutes (V n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact le_rfl
  | succ n ih =>
    intro A B C D ha hb hc hd o l
    have f := first_sub n ih _ _ _ _ ha hb hc hd o l
    have g := second_sub n ih _ _ _ _ ha hb hc hd o l
    have ab := gap_mono n ha hb hc o
    have ad := gap_mono n hb hc hd l
    rw [gap_neg n C B,gap_neg n C D] at ad
    rw [advantage n ha hb,advantage n hc hb] at ab
    rw [advantage n hc hb,advantage n hc hd] at ad
    rw [bellman n ha hb,bellman n hc hd,bellman n ha hd,bellman n hc hb]
    apply pair_swap
    apply max_le_add_of_pairs
    all_goals linarith only [f,g,ab,ad]
  where
    pair_swap {a b c d : ℝ} (h : a + d ≤ c + b) : a - b ≤ c - d := by linarith
    max_le_add_of_pairs {a b c d e f g h : ℝ}
        (ac : a+c ≤ e+g) (ad : a+d ≤ f+g)
        (bc : b+c ≤ f+g) (bd : b+d ≤ f+h) :
        max a b+max c d ≤ max e f+max g h := by
      rw [max_add,add_max,add_max]
      exact max_le (max_le (ac.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (ad.trans (add_le_add (le_max_right _ _) (le_max_left _ _))))
        (max_le (bc.trans (add_le_add (le_max_right _ _) (le_max_left _ _)))
          (bd.trans (add_le_add (le_max_right _ _) (le_max_right _ _))))

lemma passive_inc (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (h : improves B D) : commit n A D - commit n A B ≤ V n A D - V n A B := by
  have w := reserve_mono n hb ha hd h
  rw [regret n ha hb,regret n ha hd] at w
  linarith only [w]

theorem commitment_sub (n : ℕ) : Substitutes (commit n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact le_rfl
  | succ n ih => exact branch ih (value_sub n) (passive_inc n)

end
end BerryInteractions
#print axioms BerryInteractions.value_sub
#print axioms BerryInteractions.commitment_sub
