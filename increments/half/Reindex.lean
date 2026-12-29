import IndependenceBound
import StarProbability

/-! Relabel a chosen independent set as the final vertices. All edges
among the remaining vertices are retained as the old core. -/
namespace OMA.S_half_connected_spanning_subgraphs.Decompose
open SimpleGraph Finset Stars Bundle Cuts
open scoped Classical
variable {n k N : ℕ}

lemma back (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) :
    (G.comap e).comap e.symm=G := by
  ext i j
  simp only [comap_adj,Equiv.apply_symm_apply]

lemma relabel_count (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) :
    connectingCount (G.comap e)=connectingCount G := by
  unfold connectingCount
  symm
  refine Set.ncard_congr (fun F _ => F.comap e) ?_ ?_ ?_
  · rintro F ⟨h,hc⟩
    exact ⟨fun _ _ he => h he,(Iso.comap e F).connected_iff.mpr hc⟩
  · intro F H _ _ he
    rw [← back F e,← back H e,he]
  rintro F ⟨h,hc⟩
  refine ⟨F.comap e.symm,⟨?_,(Iso.comap e.symm F).connected_iff.mpr hc⟩,back F e.symm⟩
  intro i j he
  have hh : G.Adj (e (e.symm i)) (e (e.symm j)) := h he
  simpa only [Equiv.apply_symm_apply] using hh

lemma relabel_edges (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) :
    (G.comap e).edgeSet.ncard = G.edgeSet.ncard := by
  have he : G.comap e=G.map e.symm.toEmbedding := (map_symm G e).symm
  rw [he,edgeSet_map,Set.ncard_image_of_injective _ (e.symm.toEmbedding.sym2Map.injective)]

theorem relabel_half (G : SimpleGraph (Fin N)) (e : Fin n ≃ Fin N) :
    IsHalfConnected (G.comap e) ↔ IsHalfConnected G := by
  rw [IsHalfConnected,IsHalfConnected,relabel_count,relabel_edges]

theorem order_set (I : Finset (Fin N)) (hi : I.card=k) :
    ∃ e : Fin (N-k+k) ≃ Fin N, ∀ i, e (tip (N-k) k i) ∈ I := by
  let a : Fin (N-k) ≃ {x : Fin N // x ∉ I} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun x => x ∈ I)]
      simp [hi])
  let b : Fin k ≃ {x : Fin N // x ∈ I} := Fintype.equivOfCardEq (by simp [hi])
  let u := (finSumFinEquiv (m:=N-k) (n:=k)).symm
  let e := ((u.trans (Equiv.sumCongr a b)).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl (fun x => x ∈ I))
  refine ⟨e,fun i => ?_⟩
  have he : u (tip (N-k) k i) = .inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i : Fin (N-k) ⊕ Fin k)
  have hf : e (tip (N-k) k i)=(b i).val := by
    unfold e
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,he]
    rfl
  rw [hf];exact (b i).property

noncomputable def rows (F : SimpleGraph (Fin (n+k))) : Fans n k :=
  fun i => univ.filter (fun j => F.Adj (tip n k i) (old n k j))

def core (F : SimpleGraph (Fin (n+k))) := F.comap (old n k)

theorem reconstruct (F : SimpleGraph (Fin (n+k)))
    (h : ∀ i j, ¬F.Adj (tip n k i) (tip n k j)) :
    Stars.attach (core F) (rows F) = F := by
  let H := Stars.attach (core F) (rows F)
  have ht (i : Fin k) (x : Fin (n+k)) :
      H.Adj (tip n k i) x ↔ F.Adj (tip n k i) x := by
    rw [show H=Stars.attach (core F) (rows F) from rfl,adj_tip]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    intro he
    obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective x
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    exact (h _ j he).elim
  ext x y
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective x
  · obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective y
    · change H.Adj (old n k i) (old n k j) ↔ F.Adj (old n k i) (old n k j)
      refine ⟨?_,fun e => Or.inl (SimpleGraph.map_adj_apply.mpr e)⟩
      rintro (e|e)
      · change (core F).Adj i j;exact SimpleGraph.map_adj_apply.mp e
      obtain ⟨z,_,e|e⟩ := at_link e
      · exact (apart _ z.1 e.2).elim
      exact (apart _ z.1 e.2).elim
    exact (adj_comm _ _ _).trans ((ht j _).trans (adj_comm _ _ _))
  exact ht i _

theorem expose (G : SimpleGraph (Fin N)) (I : Finset (Fin N)) (hi : I.card=k)
    (hs : Stable G I) :
    ∃ (H : SimpleGraph (Fin (N-k))) (T : Fans (N-k) k),
      connectingCount (Stars.attach H T)=connectingCount G ∧
      (Stars.attach H T).edgeSet.ncard=G.edgeSet.ncard := by
  obtain ⟨e,he⟩ := order_set I hi
  let F := G.comap e
  have h : ∀ i j, ¬ F.Adj (tip (N-k) k i) (tip (N-k) k j) :=
    fun i j => hs _ (he i) _ (he j)
  exact ⟨core F,rows F,by rw [reconstruct F h];exact relabel_count G e,
    by rw [reconstruct F h];exact relabel_edges G e⟩

#print axioms relabel_count
#print axioms relabel_edges
#print axioms order_set
#print axioms reconstruct
#print axioms expose
end OMA.S_half_connected_spanning_subgraphs.Decompose
