import Opposite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A uniform packing consequence of exact balance. No spanning tree packing
criterion is invoked. Instead a feasible complementary pair is first obtained. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma complete_pair (h : ∀ i j, i≠j → G.Adj i j) {a b c d : Fin n}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    ∃ F ≤ G, both G F := by
  let F := SimpleGraph.fromRel (fun i j : Fin n => (i=a ∧ j≠b) ∨ (i=b ∧ j=c))
  have red (i : Fin n) (ha : a≠i) (hb : i≠b) : F.Adj a i :=
    ⟨ha,Or.inl (Or.inl ⟨rfl,hb⟩)⟩
  have linkbc : F.Adj b c := ⟨hbc,Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  have blue (i : Fin n) (hb : b≠i) (hc : i≠c) : (G \ F).Adj b i := by
    refine ⟨h _ _ hb,?_⟩
    intro e
    rcases e.2 with (e|e)|(e|e)
    · exact hab e.1.symm
    · exact hc e.2
    · exact e.2 rfl
    exact hb e.1.symm
  have linkdc : (G \ F).Adj d c := by
    refine ⟨h _ _ hcd.symm,?_⟩
    intro e
    rcases e.2 with (e|e)|(e|e)
    · exact had e.1.symm
    · exact hbd e.1.symm
    · exact hac e.1.symm
    exact hbc e.1.symm
  refine ⟨F,fun i j e => h i j e.ne,?_,?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨a,fun i => ?_⟩
    by_cases ha : a=i
    · rw [ha]
    by_cases hb : i=b
    · rw [hb];exact (red c hac hbc.symm).reachable.trans linkbc.symm.reachable
    exact (red i ha hb).reachable
  rw [connected_iff_exists_forall_reachable]
  refine ⟨b,fun i => ?_⟩
  by_cases hb : b=i
  · rw [hb]
  by_cases hc : i=c
  · rw [hc];exact (blue d hbd hcd.symm).reachable.trans linkdc.reachable
  exact (blue i hb hc).reachable

theorem connected_pair (hn : 4≤n) (hg : IsHalfConnected G) :
    ∃ F ≤ G, both G F := by
  by_cases h : ∀ i j, i≠j → G.Adj i j
  · exact complete_pair h (a:=⟨0,by omega⟩) (b:=⟨1,by omega⟩)
      (c:=⟨2,by omega⟩) (d:=⟨3,by omega⟩) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
  push Not at h
  obtain ⟨i,j,hij,he⟩ := h
  have hp : 0 < pr G (both G) := lt_of_lt_of_le (by positivity) (nonedge_lower hg hij he)
  by_contra h0
  have hs : {F | F ≤ G ∧ both G F} = ∅ :=
    Set.eq_empty_of_forall_notMem fun F hF => h0 ⟨F,hF⟩
  simp only [pr,ways,hs,Set.ncard_empty,Nat.cast_zero,zero_div,lt_self_iff_false] at hp

theorem two_trees (hn : 4≤n) (hg : IsHalfConnected G) :
    ∃ A B : SimpleGraph (Fin n), A ≤ G ∧ B ≤ G ∧ A.IsTree ∧ B.IsTree ∧ Disjoint A B := by
  obtain ⟨F,hF,hc,hd⟩ := connected_pair hn hg
  obtain ⟨A,hA,htA⟩ := hc.exists_isTree_le
  obtain ⟨B,hB,htB⟩ := hd.exists_isTree_le
  exact ⟨A,B,hA.trans hF,hB.trans sdiff_le,htA,htB,disjoint_sdiff_self_right.mono hA hB⟩

#print axioms complete_pair
#print axioms connected_pair
#print axioms two_trees
end OMA.S_half_connected_spanning_subgraphs.Opposite
