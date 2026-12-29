import CutRepairCost

/-! Arbitrarily high local edge connectivity in the surviving core
and arbitrarily small probability of a change on any sub-deletion. -/
namespace OMA.S_half_connected_spanning_subgraphs.Local
open SimpleGraph Finset Cuts Retain Dom Join FairStates
open scoped Classical
variable {n k d t : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {ε : ℝ}

def Protected (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (t : ℕ) :=
  ∀ v ∈ I, ∀ x y, G.Adj v x → G.Adj v y → ∀ D : SimpleGraph (Fin n),
    D.edgeSet.ncard ≤ t → (rest (G \ D) I).Reachable x y

theorem choose_strong (h : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite)
    (hk : 0<k) (d t : ℕ) (he : 0<ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ Joined G I ∧
      Protected G I t ∧ pr G (changes I) < ε := by
  have h0 : (0:ℝ)<min ε (min (1/2) (1/2^(t+4))) := lt_min he (lt_min (by norm_num) (by positivity))
  obtain ⟨n,G,I,hn,hg,hi,hq⟩ := robust h hk d h0
  rw [lt_min_iff,lt_min_iff] at hq
  exact ⟨n,G,I,hn,hg,hi,actually_joined hg hq.2.1,
    fun _ hv _ _ ex ey D hd => resistant hg hi.1 hq.2.2 hv ex ey D hd,hq.1⟩

theorem protected_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ k d t : ℕ, 0<k → ∀ ε : ℝ, 0<ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ Joined G I ∧
      Protected G I t ∧ pr G (changes I) < ε := by
  refine ⟨fun h _ d t hk _ he => choose_strong h hk d t he,?_⟩
  intro h
  apply robust_iff.mpr
  intro k d hk ε he
  obtain ⟨n,G,I,hn,hg,hi,_,_,hp⟩ := h k d 1 hk ε he
  exact ⟨n,G,I,hn,hg,hi,hp⟩

#check protected_iff
#print axioms choose_strong
#print axioms protected_iff
end OMA.S_half_connected_spanning_subgraphs.Local
