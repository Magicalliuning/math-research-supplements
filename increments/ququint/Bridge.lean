import Energy
import Shear

/-!
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The bridge to the original formulation uses @TheBeems's parent reduction and
@longvvy's R2.H1 proof. No open conjecture is imported as a theorem.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintBridge
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1

theorem toParent : H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 :=
  OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.main
    QuquintAxis.energy QuquintShear.shear

theorem interval (c V : ℝ) (hv : 0 ≤ V)
    (h : 25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625) :
    113 / 1625 < c ∧ c < 137 / 1625 ∧ V < 12 / 105625 ∧
    144 / 105625 < 13 / 12 * (c - 1 / 25) * (37 / 325 - c) - V := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hc
    nlinarith [sq_nonneg (c - 113 / 1625)]
  · by_contra! hc
    nlinarith [sq_nonneg (c - 137 / 1625)]
  · nlinarith [sq_nonneg (c - 1 / 13)]
  · nlinarith [sq_nonneg (c - 1 / 13)]

theorem exactWindow : OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 ↔ H3 := by
  refine ⟨?_, toParent⟩
  intro parent ψ hn S W A sym C c V D E h _ _
  obtain ⟨lo, hi, _, margin⟩ := interval c V (by unfold V; positivity) h
  exact parent ψ hn (by change 1/25 < c; linarith) (by change c < 37/325; linarith)
    (by change V < D; unfold D; linarith only [margin])
end QuquintBridge
