import OMAStatements.S_two_ququint_maximal_stabilizer_entropy
import Mathlib

-- Reduction two-ququint-maximal-stabilizer-entropy.R2
-- Credit: @TheBeems
-- Separate the two axes of the fourth-moment autocorrelation formula.
-- After centering the 24 nonzero shifts, only an interior collision
-- interval with small shift variance can need off-axis compensation.
namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (Finset.univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    (∑ u ∈ S, C u) = 1 - c ∧
      purity ψ = c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (Finset.univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    1 / 25 < c → c < 37 / 325 → V < D → D - V ≤ E

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2
