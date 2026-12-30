import Reduction
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1
example : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3.H2 := OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.main
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.chord
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.lower
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.margin
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.region
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.main

open OMA.S_finance_berry_two_armed_bandit

-- 101 pulls. Both test states meet the strict hypotheses of R3.H2.
theorem low_example :
    let a : ℝ := 1/200
    let b : ℝ := 99/200
    let c : ℝ := 3/100
    let d : ℝ := 297/100
    a/(a+b) = c/(c+d) ∧ a+b < c+d ∧ c+d+4 < a+b+100 ∧
      (c+d)/(c+d+100) < 100*(a+b)/(a+b+1) ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,region 99 _ _ _ _ 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

theorem high_example :
    let a : ℝ := 1/250
    let b : ℝ := 4/250
    let c : ℝ := 3/5
    let d : ℝ := 12/5
    a/(a+b) = c/(c+d) ∧ a+b < c+d ∧ c+d+4 < a+b+100 ∧
      (c+d)/(c+d+100) < 100*(a+b)/(a+b+1) ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,region 99 _ _ _ _ (4/5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num
#print axioms low_example
#print axioms high_example
