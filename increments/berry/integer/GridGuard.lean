import GridReduction
import Cell
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R3
open OMA.S_finance_berry_two_armed_bandit
example : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3.H2 :=
  OMA.R_finance_berry_two_armed_bandit_R3_H2_R3.main

theorem integer_split_iff :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a+b ≤ c+d →
      c/(c+d) ≤ a/(a+b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔ H1 ∧ H2 := by
  constructor
  · intro full
    constructor
    · intro w F hw start step n a b c d ha hb hc hd hs he _ _ U V W hV
      have q := full (n+1) ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by rw [← add_div,← add_div,div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast hs.le)
        (by
          rw [ratio c d w hw, ratio a b w hw,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have ho : (a:ℝ)*d=(c:ℝ)*b := by exact_mod_cast he
          linarith)
      have z := (order_iff F w start step hw (n+1) a b c d ha hb hc hd).mp q
      rw [step] at z
      dsimp only at z
      unfold V at hV
      rw [Nat.sub_eq_zero_of_le hV,mul_zero,add_zero] at z
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) z
    · intro w F hw start step n a b c d ha hb hc hd hs he _ _ U V W _ _
      have q := full (n+1) ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by rw [← add_div,← add_div,div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast hs.le)
        (by
          rw [ratio c d w hw,ratio a b w hw,div_le_div_iff₀ (by positivity) (by positivity)]
          have ho : (a:ℝ)*d=(c:ℝ)*b := by exact_mod_cast he
          linarith)
      have z := (order_iff F w start step hw (n+1) a b c d ha hb hc hd).mp q
      rw [step] at z
      dsimp only at z
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) z
  rintro ⟨h₁,h₂⟩ n a b c d ha hb hc hd hs he
  exact extend n (all_equal h₁ h₂ n) a b c d ha hb hc hd hs he

#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R3.main
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R3.grid
#print axioms integer_split_iff

-- Both regimes occur with a strictly positive opponent-success term.
theorem split_examples :
    let F := BerryGrid.cell
    (2+2+4*2 < 1+1+(5+1)*2 ∧
      (F 2 5 1 1 2 2).2 ≤ (F 2 5 1 1 2 2).1 ∧
      (F 2 5 1 3 2 2).1 ≤ (F 2 5 1 3 2 2).2 ∧
      (F 2 5 1 1 4 2).1 < (F 2 5 1 1 4 2).2) ∧
    (7+35+4*5 < 3+15+(8+1)*5 ∧ 3+15+5 < 7+35 ∧
      (F 5 8 3 15 7 35).2 ≤ (F 5 8 3 15 7 35).1 ∧
      (F 5 8 3 20 7 35).2 < (F 5 8 3 20 7 35).1 ∧
      (F 5 8 3 15 12 35).1 < (F 5 8 3 15 12 35).2) := by
  decide +kernel
#print axioms split_examples
