import PrismCounts
import MaskEntropy

/-! The four-cycle face of Weiss's triangular prism example and a
degree-preserving switch. Reveal the two non-isolation bits and then
the full state. Even with recovery the charge data can agree at every
position while the half property differs. -/
namespace OMA.S_half_connected_spanning_subgraphs.Prism
open SimpleGraph Finset RootDP Stars Masks Bundle

def before : Fans 5 2 := fun i => if i=0 then {0,1,2,4} else {1,2,3}
def after : Fans 5 2 := fun i => if i=0 then {1,2,3,4} else {0,1,2}

lemma old_edges {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) (x y : Fin n) :
    (Stars.attach G S).Adj (old n k x) (old n k y) ↔ G.Adj x y := by
  refine ⟨?_,fun e => Or.inl (SimpleGraph.map_adj_apply.mpr e)⟩
  rintro (h|h)
  · exact SimpleGraph.map_adj_apply.mp h
  obtain ⟨z,_,e|e⟩ := at_link h
  · exact (apart y z.1 e.2).elim
  exact (apart x z.1 e.2).elim

lemma incidence {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k)
    (x : Fin n) (i : Fin k) :
    (Stars.attach G S).Adj (tip n k i) (old n k x) ↔ x ∈ S i := by
  rw [adj_tip]
  exact ⟨fun ⟨_,h,he⟩ => (old n k).injective he ▸ h,fun h => ⟨_,h,rfl⟩⟩

lemma identify (L : Finset (Fin 7 × Fin 7)) (U : Fans 5 2)
    (h1 : ∀ x y, (listed L).Adj (old 5 2 x) (old 5 2 y) ↔ (listed base).Adj x y)
    (h2 : ∀ i x, (listed L).Adj (tip 5 2 i) (old 5 2 x) ↔ x ∈ U i)
    (h3 : ∀ i j, ¬(listed L).Adj (tip 5 2 i) (tip 5 2 j)) :
    listed L = Stars.attach (listed base) U := by
  ext x y
  obtain ⟨x|i,rfl⟩ := (finSumFinEquiv (m:=5) (n:=2)).surjective x
  · obtain ⟨y|j,rfl⟩ := (finSumFinEquiv (m:=5) (n:=2)).surjective y
    · exact (h1 x y).trans (old_edges _ _ _ _).symm
    exact (adj_comm _ _ _).trans (((h2 j x).trans (incidence _ _ _ _).symm).trans (adj_comm _ _ _))
  obtain ⟨y|j,rfl⟩ := (finSumFinEquiv (m:=5) (n:=2)).surjective y
  · exact (h2 i y).trans (incidence _ _ _ _).symm
  refine iff_of_false (h3 i j) ?_
  intro e
  obtain ⟨z,_,h⟩ := (adj_tip (listed base) U i (tip 5 2 j)).mp e
  exact apart z j h

theorem left_form : listed left = Stars.attach (listed base) before := by
  apply identify <;> simp only [listed,fromRel_adj] <;> decide +kernel

theorem right_form : listed right = Stars.attach (listed base) after := by
  apply identify <;> simp only [listed,fromRel_adj] <;> decide +kernel

theorem fixed : ∀ i, (before i).card=(after i).card := by decide +kernel

open scoped Classical in
theorem counter :
    IsHalfConnected (listed left) ∧ ¬IsHalfConnected (listed right) ∧
    Function.Injective (message (listed left) (tip 5 2)) ∧
    Function.Injective (message (listed right) (tip 5 2)) ∧
    (∃ e : State (listed left) ≃ State (listed right),
      ∀ F, readout (listed right) (tip 5 2) (e F) = readout (listed left) (tip 5 2) F) ∧
    cost (listed left) (tip 5 2) = cost (listed right) (tip 5 2) := by
  refine ⟨compare.1,compare.2,recovery _,recovery _,?_⟩
  rw [left_form,right_form]
  exact ⟨transport (listed base) fixed,same_charge (listed base) fixed⟩

#print axioms left_form
#print axioms right_form
#print axioms counter
end OMA.S_half_connected_spanning_subgraphs.Prism
