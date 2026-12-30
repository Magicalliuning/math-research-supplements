import LocalFields
import Reindex

/-! Expose any independent vertex set as the last positions, then
transport the nonzero-neighborhood labeling back to the original graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Cuts Decompose
open scoped Classical
variable {N n k : ℕ} {G : SimpleGraph (Fin N)} {I : Finset (Fin N)}

lemma proper_stable (hn : 2≤N) (hc : ¬3∣connectingCount G) (hs : Stable G I) :
    I.card < N := by
  have hh : 0 < connectingCount G := Nat.pos_of_ne_zero fun he => hc (he.symm ▸ dvd_zero _)
  obtain ⟨F,hf,hf'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hh
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  have he : a≠b := by simp [a,b]
  obtain ⟨i,hi,_⟩ := FairStates.live_of_connected hf hf' he
  have hne : I≠univ := by
    intro hh
    subst I
    exact hs a (mem_univ _) i (mem_univ _) hi
  simpa only [card_univ,Fintype.card_fin] using card_lt_card
    (show I ⊂ univ from Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)

lemma row_as_neighbors (e : Fin (n+k) ≃ Fin N) (G : SimpleGraph (Fin N))
    (hs : ∀ i j, ¬G.Adj (e (Stars.tip n k i)) (e (Stars.tip n k j))) (i : Fin k) :
    G.neighborFinset (e (Stars.tip n k i)) =
      ((rows (G.comap e) i).map (Stars.old n k)).map e.toEmbedding := by
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [mem_neighborFinset]
  change G.Adj _ (e w) ↔ e.toEmbedding w∈_
  rw [mem_map' e.toEmbedding]
  obtain ⟨j|j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective w
  · change G.Adj _ (e (Stars.old n k j)) ↔ Stars.old n k j∈_
    rw [mem_map',rows,mem_filter]
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  change G.Adj _ (e (Stars.tip n k j)) ↔ Stars.tip n k j∈_
  apply iff_of_false (hs i j)
  intro h
  obtain ⟨x,_,hx⟩ := mem_map.mp h
  exact Stars.apart x j hx

lemma labeled_rows (hn : 0<n) (e : Fin (n+k) ≃ Fin N) (hc : ¬3∣connectingCount G)
    (hs : ∀ i j, ¬G.Adj (e (Stars.tip n k i)) (e (Stars.tip n k j))) :
    ∃ z : Labels N, (∀ i,z i≠0) ∧ ∀ i, fieldAt G z (e (Stars.tip n k i)) ≠ 0 := by
  let F := G.comap e
  have hr := reconstruct F hs
  have hv : ∃ c : Fin n → Fin 3, valid c (rows F) := by
    by_contra! h
    have ht := zero_count (core F) (rows F) ⟨0,hn⟩ h
    rw [hr] at ht
    exact hc ((relabel_count G e) ▸ ht)
  obtain ⟨c,hc⟩ := hv
  let d := (Stars.splitColors n k 3).symm (c,fun _ => 0)
  let z := fun i => bit (d (e.symm i))
  refine ⟨z,fun _ => nonzero_bit _,fun i => ?_⟩
  have he (a : Fin n) : z (e (Stars.old n k a))=bit (c a) := by
    have ha := (Stars.splitColors n k 3).apply_symm_apply (c,fun _ => 0)
    have hb : d (Stars.old n k a)=c a := congrFun (congrArg Prod.fst ha) a
    unfold z
    rw [e.symm_apply_apply,hb]
  have ht : fieldAt G z (e (Stars.tip n k i))=color c (rows F i) := by
    rw [fieldAt,row_as_neighbors e G hs,combine,sum_map,sum_map]
    exact sum_congr rfl (fun a _ => he a)
  rw [ht]
  exact hc i

theorem stable_labels (hn : 2≤N) (hc : ¬3∣connectingCount G) (hs : Stable G I) :
    ∃ z : Labels N, (∀ i,z i≠0) ∧ ∀ i∈I, fieldAt G z i ≠ 0 := by
  have hp := proper_stable hn hc hs
  obtain ⟨e,he⟩ := order_set I rfl
  have h (i j) := hs _ (he i) _ (he j)
  obtain ⟨z,hz,hu⟩ := labeled_rows (by omega : 0<N-I.card) e hc h
  let f := (Stars.tip (N-I.card) I.card).trans e.toEmbedding
  have hm : univ.map f=I := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_map,card_univ,Fintype.card_fin])
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact he i
  refine ⟨z,hz,?_⟩
  intro i hi
  rw [← hm] at hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact hu j

#print axioms proper_stable
#print axioms row_as_neighbors
#print axioms labeled_rows
#print axioms stable_labels
end OMA.S_half_connected_spanning_subgraphs.Phase
