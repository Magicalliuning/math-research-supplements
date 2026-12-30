import Packed13
import PackedMore
import QuickDegree

/-! Three pairwise nonisomorphic witnesses of the same order and size. -/

open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

namespace Thirteen

variable {G H : SimpleGraph (Fin 13)}

private lemma adj_fast (L : List (Fin 13 × Fin 13)) (i j : Fin 13) :
    (listed L.toFinset).Adj i j ↔ sees L i j = true := by
  simp [listed, fromRel_adj, sees]

private def strong (G : SimpleGraph (Fin 13)) : Prop :=
  ∃ i, valency G i = 3 ∧ ∀ j, G.Adj i j → 6 ≤ valency G j

private def twice (G : SimpleGraph (Fin 13)) : Prop :=
  ∃ i j, i ≠ j ∧ valency G i = 3 ∧ valency G j = 3

private lemma strong_map (e : G ≃g H) (h : strong G) : strong H := by
  obtain ⟨i,hi,hs⟩ := h
  refine ⟨e i,(valency_map e i).trans hi,?_⟩
  intro y
  obtain ⟨j,rfl⟩ := e.surjective y
  intro he
  rw [valency_map e]
  exact hs j (e.map_rel_iff'.mp he)

private lemma twice_map (e : G ≃g H) (h : twice G) : twice H := by
  obtain ⟨i,j,hne,hi,hj⟩ := h
  exact ⟨e i,e j,e.injective.ne hne,(valency_map e i).trans hi,(valency_map e j).trans hj⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private lemma first_strong : strong (listed edges13.toFinset) := by
  refine ⟨0, ?_, ?_⟩
  · rw [degree_fast]; decide +kernel
  · simp only [degree_fast]
    simp only [adj_fast]
    decide +kernel

private lemma second_weak : ¬strong (listed edges13b.toFinset) := by
  unfold strong
  simp only [degree_fast]
  simp only [adj_fast]
  decide +kernel

private lemma first_twice : twice (listed edges13.toFinset) := by
  refine ⟨0,8,by decide,?_,?_⟩ <;> rw [degree_fast] <;> decide +kernel

private lemma second_twice : twice (listed edges13b.toFinset) := by
  refine ⟨3,12,by decide,?_,?_⟩ <;> rw [degree_fast] <;> decide +kernel

private lemma third_single : ¬twice (listed edges13c.toFinset) := by
  unfold twice
  simp only [degree_fast]
  decide +kernel

theorem distinct_witnesses :
    ∃ A B C : SimpleGraph (Fin 13),
      IsHalfConnected A ∧ IsHalfConnected B ∧ IsHalfConnected C ∧
      IsEmpty (A ≃g B) ∧ IsEmpty (A ≃g C) ∧ IsEmpty (B ≃g C) :=
  ⟨_,_,_,packed13,packed13b,packed13c,
    ⟨fun e => second_weak (strong_map e first_strong)⟩,
    ⟨fun e => third_single (twice_map e first_twice)⟩,
    ⟨fun e => third_single (twice_map e second_twice)⟩⟩

#print axioms distinct_witnesses

end Thirteen
end OMA.S_half_connected_spanning_subgraphs
