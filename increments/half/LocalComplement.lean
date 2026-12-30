import LocalPhase

namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def localAt (G : SimpleGraph (Fin n)) (a : Fin n) :=
  toggle G (inside (G.neighborFinset a))

lemma local_adj (G : SimpleGraph (Fin n)) (a i j : Fin n) :
    (localAt G a).Adj i j ↔ (G.Adj i j ↔ ¬(i≠j ∧ G.Adj a i ∧ G.Adj a j)) := by
  rw [localAt,toggle_adj]
  simp only [inside,mem_neighborFinset]

lemma center (G : SimpleGraph (Fin n)) (a i : Fin n) :
    (localAt G a).Adj a i ↔ G.Adj a i := by simp [local_adj]

lemma local_twice (G : SimpleGraph (Fin n)) (a : Fin n) : localAt (localAt G a) a=G := by
  ext i j
  rw [local_adj,center,center,local_adj]
  tauto

lemma local_label (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) (a : Fin n) :
    localAt (G.comap e) a = (localAt G (e a)).comap e := by
  ext i j
  simp only [local_adj,comap_adj,ne_eq,e.injective.eq_iff]

lemma local_spoke (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    localAt (spoke G A) 0=atZero G A := by
  ext x y
  unfold atZero
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => simp
    | succ j => rw [center,spoke_zero,spoke_zero]
  | succ i =>
    induction y using Fin.cases with
    | zero => rw [adj_comm,center,spoke_zero,adj_comm,spoke_zero]
    | succ j =>
      rw [local_adj,spoke_old,spoke_zero,spoke_zero,spoke_old,toggle_adj]
      simp only [inside,ne_eq,Fin.succ_inj]

lemma degree_spoke (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (spoke G A).degree 0=A.card := by
  have he : (spoke G A).neighborFinset 0=push A := by
    ext i
    rw [mem_neighborFinset]
    induction i using Fin.cases with
    | zero => simp [push_zero]
    | succ j => rw [spoke_zero,push_mem]
  rw [← card_neighborFinset_eq_degree,he,push,card_map]

lemma degree_label (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) (a : Fin n) :
    (G.comap e).degree a=G.degree (e a) := by
  have he : ((G.comap e).neighborFinset a).map e.toEmbedding = G.neighborFinset (e a) := by
    ext i
    obtain ⟨x,rfl⟩ := e.surjective i
    change e.toEmbedding x∈_ ↔ _
    rw [mem_map',mem_neighborFinset,mem_neighborFinset]
    rfl
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,← he,card_map]

theorem perm_mod (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) (a : Fin n) :
    normCount (G.comap e) ≡ normCount G [ZMOD 3] := by
  have hh := total_perm G e
  rw [three_score a,three_score a] at hh
  have he : score (G.comap e)=score G := by linarith
  refine (score_mod a _).symm.trans ?_
  rw [he]
  exact score_mod a G

theorem local_mod (G : SimpleGraph (Fin n)) (hn : 2≤n) (x : Fin n) :
    normCount (localAt G x) ≡ (-1:ℤ)^(G.degree x+1)*normCount G [ZMOD 3] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e := Equiv.swap (0 : Fin (m+2)) x
  have he : e 0=x := Equiv.swap_apply_left _ _
  let H := G.comap e
  have h0 := at_zero_mod (0:Fin (m+1)) (remove H) (first H)
  rw [← local_spoke,put_back] at h0
  have hs : H.neighborFinset 0 = push (first H) := by
    ext i
    rw [mem_neighborFinset]
    induction i using Fin.cases with
    | zero => simp [push_zero]
    | succ j => rw [push_mem,first,mem_filter];simp
  have hd : (first H).card=G.degree x := by
    have h1 : H.degree 0=(first H).card := by
      rw [← card_neighborFinset_eq_degree,hs,push,card_map]
    rw [← h1]
    exact (degree_label G e 0).trans (by rw [he])
  rw [hd,show localAt H 0=(localAt G x).comap e by rw [show H=G.comap e from rfl,local_label,he]] at h0
  exact (perm_mod _ e x).symm.trans (h0.trans ((perm_mod G e x).mul_left _))

#print axioms local_twice
#print axioms local_spoke
#print axioms local_mod
end OMA.S_half_connected_spanning_subgraphs.Phase
