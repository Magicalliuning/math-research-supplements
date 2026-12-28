import Joined23a
import JoinTwist
import QuickDegree

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case23a
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 13 ↪ Fin 23 where
  toFun i := ⟨if i.val < 2 then 22-i.val else 10+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 23) := GL.map embedL ⊔ GR.map reversedR

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 21 4
  unfold graph alternative GL HL GR HR
  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 23),
    IsHalfConnected A ∧ IsHalfConnected B ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case23a
