import ParentData

/-!
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The exact equivalence is for every normalized complex state, including zeros.
-/
namespace QuquintGlobal
open OMA.S_two_ququint_maximal_stabilizer_entropy
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2
open OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
open Finset

theorem formula (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    purity ψ = 49/625 + (E + V - D) := by
  intro S C c V D E
  have mass : (∑ u ∈ S, C u) = 1-c := (proof_H1 ψ hn).1
  have parts : purity ψ = c^2 + 2 * (∑ u ∈ S, C u ^ 2) + E := (proof_H1 ψ hn).2
  let a := (1-c)/24
  have hex (u) : (C u - a)^2 = C u^2 - 2*a*C u + a^2 := by ring
  have hv : V = 2 * ((∑ u ∈ S, C u ^ 2) - (1-c)^2 / 24) := by
    change 2 * (∑ u ∈ S, (C u - a)^2) = _
    simp_rw [hex]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass, sum_const,
      show S.card = 24 by simp [S, F2, ZMod.card], nsmul_eq_mul]
    unfold a
    ring
  rw [parts, hv]
  unfold D
  ring

theorem exact :
    (∀ ψ : F2 → ℂ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔
      OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.H3 := by
  rw [← QuquintBridge.exactWindow]
  refine ⟨?_, parentToGlobal proof_H1⟩
  intro global ψ hn S C c E V D _ _ _
  have eq : purity ψ = 49/625 + (E + V - D) := formula ψ hn
  linarith only [eq, global ψ hn]
end QuquintGlobal
