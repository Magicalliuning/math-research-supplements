import Swap21a
import Swap21b

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs
open Join
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

namespace Case21a
theorem same_card_pow : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_counts (H := GL) h₁ h₂ h₃).2
end Case21a

namespace Case21b
theorem same_card_pow : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_counts (H := GL) h₁ h₂ h₃).2
end Case21b

private theorem card_diff {A B : SimpleGraph (Fin 21)}
    (h : 2 ^ A.edgeSet.ncard ≠ 2 ^ B.edgeSet.ncard) : IsEmpty (A ≃g B) :=
  ⟨fun e => h (congrArg (fun k => (2:ℕ)^k) (Set.ncard_congr' e.mapEdgeSet))⟩

theorem four21 : ∃ A B C D : SimpleGraph (Fin 21),
    IsHalfConnected A ∧ IsHalfConnected B ∧ IsHalfConnected C ∧ IsHalfConnected D ∧
    IsEmpty (A ≃g B) ∧ IsEmpty (A ≃g C) ∧ IsEmpty (A ≃g D) ∧
    IsEmpty (B ≃g C) ∧ IsEmpty (B ≃g D) ∧ IsEmpty (C ≃g D) := by
  have h : 2 ^ Case21a.graph.edgeSet.ncard ≠ 2 ^ Case21b.graph.edgeSet.ncard := by
    rw [Case21a.checked.2.1, Case21b.checked.2.1]
    decide +kernel
  refine ⟨_, _, _, _, Case21a.checked.1, Case21a.alternative_half,
    Case21b.checked.1, Case21b.alternative_half, Case21a.separate,
    card_diff h, card_diff ?_, card_diff ?_, card_diff ?_, Case21b.separate⟩
  · rwa [← Case21b.same_card_pow]
  · rwa [← Case21a.same_card_pow]
  · rwa [← Case21a.same_card_pow, ← Case21b.same_card_pow]

#print axioms four21
end OMA.S_half_connected_spanning_subgraphs
