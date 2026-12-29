import RayProof
import RayMonotone

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R2 (H1 H2)

lemma origin_ray (full : OMA.R_finance_berry_two_armed_bandit_R1.H1)
    (n : ℕ) (p r s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hr : 1 ≤ r) (hs : 0 < s) :
    pullSecond n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s)) ≤
      pullFirst n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s)) := by
  have hq := sub_pos.mpr hp1
  have hr0 : 0 < r := by linarith
  have ht := mul_pos hr0 hs
  have pair (z : ℝ) : p*z+(1-p)*z=z := by ring
  exact full n _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [pair,pair];exact le_mul_of_one_le_left hs.le hr)
    (by rw [pair,pair,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne'])

theorem equal_iff_midpoint :
    OMA.R_finance_berry_two_armed_bandit_R1.H1 ↔ H2 := by
  constructor
  · intro full n p r _ hp hp1 hr
    dsimp only
    intro _ u v hu huv _ _ _ _
    exact sub_nonneg.mpr (origin_ray full n p r ((u+v)/2) hp hp1 hr.le (by linarith))
  exact OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.main OMA.solution

theorem original_iff_midpoint :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔ H2 := by
  rw [← equal_iff_midpoint]
  constructor
  · intro full N a b c d ha hb hc hd hm he
    exact full N a b c d ha hb hc hd hm he.ge
  exact fun eq => OMA.R_finance_berry_two_armed_bandit_R1.main eq OMA.ray_monotone

theorem failure_iff_midpoint :
    (∃ (N : ℕ) (a b c d : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b ≤ c+d ∧
      c/(c+d) ≤ a/(a+b) ∧ pullFirst N a b c d < pullSecond N a b c d) ↔ ¬ H2 := by
  rw [← original_iff_midpoint]
  push Not
  rfl

#print axioms OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.between_zeros
#print axioms OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.rational_ray
#print axioms OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.main
#print axioms OMA.solution
#print axioms OMA.ray_monotone
#print axioms equal_iff_midpoint
#print axioms original_iff_midpoint
#print axioms failure_iff_midpoint
