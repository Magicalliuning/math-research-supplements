import Nested
import Realization
import Necessary
import Separation

namespace OMA.S_half_connected_spanning_subgraphs
open Join
-- The exact graph and order statements from the OMA question.
example {n : ℕ} (G : SimpleGraph (Fin n)) : IsHalfConnected G ↔
    2 * {A : SimpleGraph (Fin n) | A ≤ G ∧ A.Connected}.ncard = 2 ^ G.edgeSet.ncard :=
  Iff.rfl

example : (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ H : Piece k, Free H ∧ NormHit H) →
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite :=
  unbounded_double

#print connectingCount
#print IsHalfConnected
#check exact_double
#check unbounded_double
#check exclusive_contact
#check no_twin_double
#check separation
#print axioms anchor_counts
#print axioms exact_double
#print axioms unbounded_double
#print axioms paired_cut
#print axioms exclusive_contact
#print axioms no_twin_double
#print axioms separation
end OMA.S_half_connected_spanning_subgraphs

#check HalfUnits.small_points
#print axioms HalfUnits.small_points
#check OMA.S_half_connected_spanning_subgraphs.Join.realization_suffices
#print axioms OMA.S_half_connected_spanning_subgraphs.Join.realization_suffices
#print axioms OMA.S_half_connected_spanning_subgraphs.Join.anchor_witness

#check OMA.S_half_connected_spanning_subgraphs.Join.nested_growth
#print axioms OMA.S_half_connected_spanning_subgraphs.Join.has_height
#print axioms OMA.S_half_connected_spanning_subgraphs.Join.height_unique
#print axioms OMA.S_half_connected_spanning_subgraphs.Join.nested_growth
