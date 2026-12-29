import NeighborhoodBag
import HighRows

/-! Equivalence for the full problem. Both the number of eliminated
vertices and a degree floor are freely specified in the arithmetic task. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bags
open SimpleGraph Finset Stars Colors Decompose
open scoped Classical
variable {n k d : ℕ}

theorem half_of_bag (o : Fin n) (G : SimpleGraph (Fin n)) (u : Bag n)
    (hu : count u=k) (he : 2 * score G u = (2:ℤ)^(G.edgeSet.ncard+edges u)) :
    ∃ H : SimpleGraph (Fin (n+k)), IsHalfConnected H := by
  obtain ⟨T,rfl⟩ := realize u hu
  refine ⟨Stars.attach G T,?_⟩
  rw [← count_value o,← size_value G T] at he
  unfold IsHalfConnected
  exact_mod_cast he

theorem unbounded_iff :
    {N : ℕ | ∃ H : SimpleGraph (Fin N), IsHalfConnected H}.Infinite ↔
    ∀ k d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u : Bag n),
      0<n ∧ count u=k ∧ (∀ S, u S ≠ 0 → d < S.card) ∧
      2 * score G u = (2:ℤ)^(G.edgeSet.ncard + edges u) := by
  constructor
  · intro hi k d
    obtain ⟨n,G,T,hn,hd,hg⟩ := large_rows hi k d
    refine ⟨n,G,freq T,hn,count_freq T,
      (allowed_freq T (fun S => d < S.card)).mpr hd,?_⟩
    rw [← count_value ⟨0,hn⟩,← size_value G T]
    unfold IsHalfConnected at hg
    exact_mod_cast hg
  intro h hf
  obtain ⟨k,hk⟩ := hf.bddAbove
  obtain ⟨n,G,u,hn,hu,_,he⟩ := h k k
  obtain ⟨H,hH⟩ := half_of_bag ⟨0,hn⟩ G u hu he
  have hh := hk (show n+k ∈ {N : ℕ | ∃ A : SimpleGraph (Fin N), IsHalfConnected A}
    from ⟨H,hH⟩)
  omega

#check unbounded_iff
#print axioms half_of_bag
#print axioms unbounded_iff
end OMA.S_half_connected_spanning_subgraphs.Bags
