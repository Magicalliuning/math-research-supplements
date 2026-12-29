import IntegerArray
import BagEquivalence

/-! An exact characterization of the unbounded-order question by
off-diagonal pairs, nonnegative integers and elementary finite sums. -/
namespace OMA.S_half_connected_spanning_subgraphs.Arrays
open SimpleGraph Finset Stars Colors Bags
open scoped Classical

def Hit (k d : ℕ) : Prop :=
  ∃ (n : ℕ) (E : Pairs n) (u : Bag n), 0<n ∧ loopless E ∧ count u=k ∧
    (∀ S, u S ≠ 0 → d < S.card) ∧
    2 * test E u = (n.factorial:ℤ) * 2^(E.card + edges u)

theorem convert_hit {k d : ℕ} (h : Hit k d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n+k))), 0 < n ∧ IsHalfConnected G := by
  obtain ⟨n,E,u,hn,he,hu,_,hc⟩ := h
  obtain ⟨G,hg,ht⟩ := factory ⟨0,hn⟩ E he u hu
  refine ⟨n,G,hn,?_⟩
  rw [← ht,← hg, mul_left_comm] at hc
  have h1 : (n.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh := mul_left_cancel₀ h1 hc
  unfold IsHalfConnected
  exact_mod_cast hh

theorem original_iff :
    {N : ℕ | ∃ H : SimpleGraph (Fin N), IsHalfConnected H}.Infinite ↔
    ∀ k d : ℕ, Hit k d := by
  constructor
  · intro h k d
    obtain ⟨n,G,u,hn,hu,hf,he⟩ := unbounded_iff.mp h k d
    let E := G.edgeSet.toFinset
    have heq : G.edgeSet=(E : Set (Sym2 (Fin n))) := (Set.coe_toFinset _).symm
    have h0 : loopless E := fun _ hh => G.not_isDiag_of_mem_edgeSet ((Set.mem_toFinset).mp hh)
    refine ⟨n,E,u,hn,h0,hu,hf,?_⟩
    rw [test_eq G E heq u,mul_left_comm,he,heq,Set.ncard_coe_finset]
  intro h hf
  obtain ⟨k,hk⟩ := hf.bddAbove
  obtain ⟨n,G,hn,hg⟩ := convert_hit (h k k)
  have hh := hk (show n+k ∈ {N : ℕ | ∃ H : SimpleGraph (Fin N), IsHalfConnected H}
    from ⟨G,hg⟩)
  omega

#check original_iff
#print axioms convert_hit
#print axioms original_iff
end OMA.S_half_connected_spanning_subgraphs.Arrays
