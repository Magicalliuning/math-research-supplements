import GateProof
import Low
import R3Edge

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Verify the steps with the same parent names used by the platform.
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H1 H2 H3)

theorem closed_early (pay : H2) (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (h : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.first_two OMA.solution pay
    n a b c d ha hb hc hd hm he h

theorem gate_complete (pay : H2) (late : H3) :
    ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d :=
  OMA.R_finance_berry_two_armed_bandit_R3.main OMA.r3_edge
    (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.main OMA.r3_low
      (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.main OMA.solution pay late))

#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.main
#print axioms OMA.solution
#print axioms BerryFirstContact.BerryBuffer.interval_gain
#print axioms BerryFirstContact.BerryBuffer.transfer
#print axioms closed_early
#print axioms gate_complete
