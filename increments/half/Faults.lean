import StrongRows

/-! Preservation of the connectivity predicate for every bounded
edge failure and every sub-deletion, on the same half graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Local
open SimpleGraph Finset Cuts Retain Dom FairStates
open scoped Classical
variable {n k d t : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}

lemma remaining_edge (G D : SimpleGraph (Fin n)) (x : Fin n)
    (h : D.edgeSet.ncard < G.degree x) :
    ∃ y, (G \ D).Adj x y := by
  by_contra! hn
  have hs : G.neighborFinset x ⊆ D.neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    by_contra he
    exact hn y ⟨(mem_neighborFinset _ _ _).mp hy,he⟩
  have hh := card_le_card hs
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hh
  have he := D.degree_le_card_edgeFinset x
  rw [edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at he
  exact (not_le_of_gt h) (hh.trans he)

lemma keep_decision (hg : Good G t k I) (hn : k<n) (hp : Protected G I t)
    (D : SimpleGraph (Fin n)) (hd : D.edgeSet.ncard ≤ t) (J : Finset (Fin n)) (hj : J ⊆ I) :
    (G \ D).Connected ↔ Joined (G \ D) J := by
  constructor
  · intro hc
    apply recover hc
    intro v hv x y ex ey
    exact (hp _ (hj hv) x y ex.1 ey.1 D hd).mono (rest_anti _ hj)
  have hs : Stable (G \ D) I := fun i hi j hh e => hg.1 i hi j hh e.1
  have hm : I.card<n := by rwa [hg.2.1]
  exact attach_back hs hm (fun i hi => remaining_edge G D i (hd.trans_lt (hg.2.2 i hi))) hj

def Invariant (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (t : ℕ) :=
  ∀ D : SimpleGraph (Fin n), D.edgeSet.ncard ≤ t →
    ∀ J ⊆ I, (G \ D).Connected ↔ Joined (G \ D) J

theorem fault_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ k d t : ℕ, 0<k → ∀ ε : ℝ, 0<ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ Joined G I ∧
      Protected G I t ∧ Invariant G I t ∧ pr G (changes I) < ε := by
  constructor
  · intro h k d t hk ε he
    obtain ⟨n,G,I,hn,hg,hi,hj,hp,hq⟩ := choose_strong h hk (d+t) t he
    have ht : Good G t k I :=
      ⟨hi.1,hi.2.1,fun i h0 => (Nat.le_add_left _ _).trans_lt (hi.2.2 i h0)⟩
    exact ⟨n,G,I,hn,hg,⟨hi.1,hi.2.1,fun i h0 =>
      (Nat.le_add_right _ _).trans_lt (hi.2.2 i h0)⟩,hj,hp,keep_decision ht hn hp,hq⟩
  intro h
  apply robust_iff.mpr
  intro k d hk ε he
  obtain ⟨n,G,I,hn,hg,hi,_,_,_,hq⟩ := h k d 0 hk ε he
  exact ⟨n,G,I,hn,hg,hi,hq⟩

#check fault_iff
#print axioms remaining_edge
#print axioms keep_decision
#print axioms fault_iff
end OMA.S_half_connected_spanning_subgraphs.Local
