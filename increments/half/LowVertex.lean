import SmallCut

/-! A small crossing set confines all but a bounded number of
color classes to low-degree vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates
open scoped Classical
variable {n r t : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def boundary (G : SimpleGraph (Fin n)) :=
  univ.filter (fun x => ∃ y, G.Adj x y)

theorem boundary_card (G : SimpleGraph (Fin n)) :
    (boundary G).card ≤ 2 * G.edgeSet.ncard := by
  let I := {x : Fin n // ∃ y, G.Adj x y}
  choose f hf using (show ∀ x : I, ∃ y, G.Adj x.val y from fun x => x.property)
  let g : I → G.Dart := fun x => ⟨(x.val,f x),hf x⟩
  have hi : Function.Injective g :=
    fun _ _ e => Subtype.ext (congrArg (fun z : G.Dart => z.fst) e)
  have hh := Fintype.card_le_of_injective g hi
  rw [G.dart_card_eq_twice_card_edges,edgeFinset_card] at hh
  unfold I at hh
  rw [Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hh
  exact hh

theorem few_clean_labels (h : Limit G r) (c : Fin n → ℕ) :
    ∃ I : Finset (Fin n), I.card ≤ r ∧
      ∀ x, x ∉ boundary (outer G c) → c x ∈ I.image c := by
  let A := (univ : Finset (Fin n)) \ boundary (outer G c)
  obtain ⟨I,hI,hs,hc⟩ := max_stable G A
  refine ⟨I,h I hs,?_⟩
  intro x hx
  obtain ⟨y,hy,hh⟩ := mem_biUnion.mp (hc (mem_sdiff.mpr ⟨mem_univ _,hx⟩))
  refine mem_image.mpr ⟨y,hy,?_⟩
  rcases mem_insert.mp hh with he|he
  · exact congrArg c he.symm
  by_contra hn
  exact (mem_sdiff.mp (hI hy)).2 (mem_filter.mpr
    ⟨mem_univ _,x,(mem_filter.mp he).2,hn⟩)

theorem small_outside (h : Limit G r) (c : Fin n → ℕ) (U : Finset (Fin n))
    (ht : U.card+r < (labels c).card) :
    ∃ x ∉ U, G.degree x ≤ 2*(outer G c).edgeSet.ncard := by
  obtain ⟨I,hi,hr⟩ := few_clean_labels h c
  have hn : ¬ labels c ⊆ U.image c ∪ I.image c := by
    intro he
    have h1 := (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans hi)))
    exact (not_le_of_gt ht) h1
  obtain ⟨j,hj,hno⟩ := not_subset.mp hn
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  have hx : x ∉ U := fun hv => hno (mem_union.mpr (Or.inl (mem_image_of_mem c hv)))
  have hall : G.neighborFinset x ⊆ boundary (outer G c) := by
    intro y hy
    by_contra hu
    have haj := (mem_neighborFinset _ _ _).mp hy
    have he : c y=c x := by
      by_contra hne
      exact hu (mem_filter.mpr ⟨mem_univ _,x,haj.symm,hne⟩)
    exact hno (mem_union.mpr (Or.inr (he ▸ hr y hu)))
  exact ⟨x,hx,by rw [← card_neighborFinset_eq_degree];exact
    (card_le_card hall).trans (boundary_card _)⟩

theorem fresh_low (hg : IsHalfConnected G) (h : Limit G r) (hr : 0<r)
    (U : Finset (Fin n)) (hu : U.card ≤ t) (hn : t+r+1 ≤ n) :
    ∃ x ∉ U, G.degree x ≤ 2*budget r (t+r+1) := by
  obtain ⟨c,hc,he⟩ := cheap_partition hg h hr _ hn
  obtain ⟨x,hx,hv⟩ := small_outside h c U (by omega)
  exact ⟨x,hx,hv.trans (Nat.mul_le_mul_left _ he)⟩

#print axioms boundary_card
#print axioms few_clean_labels
#print axioms fresh_low
end OMA.S_half_connected_spanning_subgraphs.Cuts
