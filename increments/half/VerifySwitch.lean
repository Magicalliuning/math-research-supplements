import Gain
import Xor
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch

example : {n : ℕ | ∃ G : SimpleGraph (Fin n),
      2 * {A : SimpleGraph (Fin n) | A ≤ G ∧ A.Connected}.ncard = 2 ^ G.edgeSet.ncard}.Infinite ↔
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ H : Piece k, ∃ X, Compressed (s k) (t k) H ∧
      Clean (s k) (t k) X ∧
      2 * (connectingCount H + (cuts (s k) (t k) H X).ncard) = T H :=
  infinite_iff
#check split_transfer
#check assignment_count
#check infinite_iff
#check profile_iff
#check strict_xor
#print axioms same_totals
#print axioms split_transfer
#print axioms assignment_count
#print axioms half_iff_cut_weight
#print axioms infinite_iff
#print axioms profile_iff
#print axioms strict_xor
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
#check path_gain
#check compression_floor
#check half_floor
#print axioms path_gain
#print axioms compression_floor
#print axioms half_floor
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
