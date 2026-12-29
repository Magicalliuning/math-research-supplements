import Reduction
import Established

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1 H2)

theorem original_iff : (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔ H1 ∧ H2 := by
  constructor
  · intro full
    constructor
    · intro k a b c d ha hb hc hd he hs _ _ _ _
      exact full (k+1) a b c d ha hb hc hd hs.le he.ge
    · intro k a b c d ha hb hc hd he hs _ _ _ _
      exact full (k+1) a b c d ha hb hc hd hs.le he.ge
  · intro h
    exact OMA.R_finance_berry_two_armed_bandit_R3.main OMA.solution (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.main h.1 h.2)

#print axioms OMA.R_finance_berry_two_armed_bandit_R3.main
#print axioms OMA.solution
#print axioms original_iff

-- A counterexample to either restricted comparison also refutes the original.
theorem counterexample_iff :
    (∃ (N : ℕ) (a b c d : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b ≤ c+d ∧
      c/(c+d) ≤ a/(a+b) ∧ pullFirst N a b c d < pullSecond N a b c d) ↔
    ¬ H1 ∨ ¬ H2 := by
  rw [← not_and_or, ← original_iff]
  push Not
  rfl

#print axioms counterexample_iff
