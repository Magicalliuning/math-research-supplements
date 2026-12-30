import Core

/-! Definitions and quantifiers from the public statement attributed to
@cenyejinxi, checked by definitional equality. No goal is assumed. -/
namespace OMA.S_half_connected_spanning_subgraphs
open SimpleGraph
open scoped Classical

theorem check_count {n : ℕ} (G : SimpleGraph (Fin n)) :
    connectingCount G = {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard := rfl

theorem check_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsHalfConnected G ↔
      2 * {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard = 2^G.edgeSet.ncard := Iff.rfl

theorem check_unbounded :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    {n : ℕ | ∃ G : SimpleGraph (Fin n),
      2 * {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard = 2^G.edgeSet.ncard}.Infinite :=
  Iff.rfl

#print axioms check_count
#print axioms check_half
#print axioms check_unbounded
end OMA.S_half_connected_spanning_subgraphs
