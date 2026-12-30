import ThreeLine
import HalfPlane

/-!
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
An unconditional verification of the selection step in the three-line reduction.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
open private OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.minimizeAxis
  OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.spread from Reduction
open QuquintMinimum
namespace QuquintHalf

theorem selectAxis : OMA.R_two_ququint_maximal_stabilizer_entropy_R3.H1 := by
  intro ψ hn
  obtain ⟨φ,hφ,he,h₁,_⟩ :=
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.minimizeAxis
      W QuquintShear.shear ψ hn
  have hs : 26 * axis φ ≤ total φ :=
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.spread (W φ) h₁
  change total φ = total ψ at he
  rw [total_eq φ hφ,total_eq ψ hn] at he
  rw [total_eq φ hφ] at hs
  refine ⟨φ,hφ,by linarith only [he],massPower φ hφ,?_⟩
  change axis φ ≤ 25/26 * (purity ψ - 1/13)
  linarith

theorem spectral_iff :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R3.H2 ↔ ThreeLines := by
  have eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
      axis ψ < 6 / 4225 ↔ QuquintFrame.window ψ := by
    have ha := (QuquintAxis.energy ψ hn).1
    dsimp only at ha
    unfold axis W QuquintFrame.window
    rw [ha]
    dsimp only
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h ψ hn hw
    exact h ψ hn ((eq ψ hn).mpr hw)
  · intro h ψ hn hw
    exact h ψ hn ((eq ψ hn).mp hw)
end QuquintHalf
