import SmallUpperCuts

/-!
# Replacing a principal part of a complete layer by one member

Let Q have size r+d and let B be a member of size greater than d in Q.
If all r-sets of Q not containing B belong to the family, then they
and B exhaust the antichain. The ambient type need not equal Q.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A B Q E T : Finset α} {d r : ℕ}

structure Truncated (d r : ℕ) (F : Finset (Finset α)) (B Q : Finset α) : Prop where
  center : B ∈ F
  rank : d < B.card
  bounded : B.card ≤ r
  size : Q.card = r+d
  inside : B ⊆ Q
  all : ∀ U ∈ Q.powersetCard r, ¬ B ⊆ U → U ∈ F

theorem Truncated.trace (h : Truncated d r F B Q) (he : E ⊆ Q) (hc : E.card = d+1)
    (hmeet : (E ∩ B).Nonempty) (ht : T ⊆ E) (hne : T.Nonempty) :
    ∃ U ∈ F, E ∩ U = T := by
  obtain ⟨U,hu,heq⟩ := layer_nonempty_trace (h.rank.trans_le h.bounded) h.size he hc ht hne
  by_cases hbu : B ⊆ U
  · by_cases hh : E ∩ B = T
    · exact ⟨B,h.center,hh⟩
    have hsub : E ∩ B ⊆ T := (inter_subset_inter Subset.rfl hbu).trans heq.subset
    have ht2 : 1 < T.card :=
      lt_of_le_of_lt (card_pos.mpr hmeet) (card_lt_card (ssubset_of_subset_of_ne hsub hh))
    have hn : ¬ B ⊆ E := by
      intro hbe
      have hbe' := eq_of_subset_of_card_le hbe (by have := h.rank;omega)
      have hx := (inter_eq_right.mpr hbe).trans hbe'
      exact hh (Subset.antisymm hsub (ht.trans hx.symm.subset))
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hn
    obtain ⟨hib,hie⟩ := mem_sdiff.mp hi
    have hiu := hbu hib
    obtain ⟨huq,huc⟩ := mem_powersetCard.mp hu
    have hsum := card_union_add_card_inter E U
    rw [heq] at hsum
    have hq := h.size
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ E ∪ U from fun hsub' =>
      by have := card_le_card hsub';omega)
    obtain ⟨hjq,hjn⟩ := mem_sdiff.mp hj
    obtain ⟨hje,hju⟩ := not_or.mp (fun hh => hjn (mem_union.mpr hh))
    have hij : i ≠ j := fun hh => hju (hh ▸ hiu)
    have hjer : j ∉ U.erase i := fun hh => hju (mem_erase.mp hh).2
    have hmem : insert j (U.erase i) ∈ Q.powersetCard r :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hjq,(erase_subset _ _).trans huq⟩,
        by rw [card_insert_of_notMem hjer,card_erase_add_one hiu,huc]⟩
    refine ⟨_,h.all _ hmem (fun hs => notMem_erase _ _
      ((mem_insert.mp (hs hib)).resolve_left hij)),?_⟩
    rw [inter_insert_of_notMem hje,← heq]
    ext a
    have hh : a ∈ E → a ≠ i := fun ha e => hie (e ▸ ha)
    simp only [mem_inter,mem_erase]
    tauto
  exact ⟨U,h.all U hu hbu,heq⟩

theorem Truncated.exhaust (h : Truncated d r F B Q)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (ha : A ∈ F) :
    A = B ∨ A ∈ Q.powersetCard r := by
  by_cases hba : B ⊆ A
  · exact Or.inl (hac _ h.center _ ha hba).symm
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hba
  obtain ⟨hxb,hxa⟩ := mem_sdiff.mp hx
  by_cases hbig : r ≤ (Q ∩ A).card
  · obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hbig
    have hh := mem_powersetCard.mpr ⟨hu.trans inter_subset_left,hc⟩
    have hf := h.all _ hh (fun hs => hba (hs.trans (hu.trans inter_subset_right)))
    exact Or.inr ((hac _ hf _ ha (hu.trans inter_subset_right)) ▸ hh)
  have hs := card_sdiff_add_card_inter Q A
  have hq := h.size
  obtain ⟨E,hxe,he,hec⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h.inside hxb,hxa⟩))
    (show ({x} : Finset α).card ≤ d+1 by rw [card_singleton];omega) (by omega)
  have hmeet : (E ∩ B).Nonempty := ⟨x,mem_inter.mpr ⟨singleton_subset_iff.mp hxe,hxb⟩⟩
  have hsh : F.Shatters E := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨A,ha,disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp he).2⟩
    exact h.trace (he.trans sdiff_subset) hec hmeet ht hn
  have := hsh.card_le_vcDim.trans hv
  omega

theorem Truncated.classify [Fintype α] (h : Truncated d r F B Q)
    (hd : 1 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hh (A : Finset α) (ha : A ∈ F) : A ⊆ Q ∧ A.card ≤ r ∧ (A = B ∨ A.card = r) := by
    rcases h.exhaust hac hv ha with rfl | hu
    · exact ⟨h.inside,h.bounded,Or.inl rfl⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    exact ⟨hs,hc.le,Or.inr hc⟩
  apply one_middle_shadow (Q := Q) (fun A ha => (hh A ha).1) _ hd ⟨B,h.center⟩ hac hv hl
  intro A ha C hC hlt
  obtain ⟨_,_,he⟩ := hh A ha
  obtain ⟨hcq,_,he'⟩ := hh C hC
  rw [card_sdiff_of_subset hcq,h.size]
  have hle := h.bounded
  rcases he' with rfl | he'
  · rcases he with rfl | ha' <;> omega
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Truncated.exhaust
#print axioms VCShadow.FieldProof.Truncated.classify
