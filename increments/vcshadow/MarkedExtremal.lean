import MarkedRigidity

/-! On the part avoiding marks, equality forces genuine full cubes. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F M : Finset (Finset α)} {d : ℕ}
    {T A B : Finset α}

open Classical in
noncomputable def cleanPart (F M : Finset (Finset α)) :=
  F.filter fun R => ClearOf M R

omit [DecidableEq α] in
theorem clean_iff : A ∈ cleanPart F M ↔ A ∈ F ∧ ClearOf M A := by
  classical
  exact mem_filter

theorem Cube.stays_clean (hc : Cube F T B) (hm : FaceMarks d F M)
    (ht : ClearOf M T) (hk : d ≤ T.card+1) : Cube (cleanPart F M) T B := by
  obtain ⟨hdis,hc'⟩ := hc
  have hclear : ClearOf M (B ∪ T) := by
    intro S hs hsub
    have hn : ¬ T ⊆ S := by
      intro h
      have hsm := hm.small S hs
      exact ht S hs (eq_of_subset_of_card_le h (by omega)).symm.subset
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hn
    obtain ⟨hit,his⟩ := mem_sdiff.mp hi
    have hin : i ∉ B := fun hh => disjoint_left.mp hdis hh hit
    have hsub' : S ⊆ B ∪ T.erase i := by
      intro j hj
      rcases mem_union.mp (hsub hj) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => his (e ▸ hj),h⟩)
    have he := hm.above _ hs _ (hc' _ (erase_subset i T)) _ (hc' _ Subset.rfl)
      hsub' (union_subset_union Subset.rfl (erase_subset _ _))
    have hi' : i ∈ B ∪ T.erase i := he.symm ▸ mem_union_right _ hit
    exact notMem_erase _ _ ((mem_union.mp hi').resolve_left hin)
  exact ⟨hdis,fun P hp => clean_iff.mpr
    ⟨hc' _ hp,hclear.sub (union_subset_union Subset.rfl hp)⟩⟩

theorem Paid.clean_strong (h : Paid d F M) (hl : ∀ A ∈ F, d-1 ≤ A.card)
    (ht : T ∈ lowFaces d (cleanPart F M)) : Strong (cleanPart F M) T := by
  obtain ⟨hct,A,ha,hta⟩ := low_iff.mp ht
  obtain ⟨haf,hac⟩ := clean_iff.mp ha
  have hle := hl A haf
  have hsa := card_le_card hta
  obtain ⟨U,htu,hua,huc⟩ := exists_subsuperset_card_eq hta
    (show T.card ≤ max T.card (d-1) by omega) (by omega)
  have hcl := hac.sub hua
  obtain ⟨B,hb⟩ := h.strong hcl (low_iff.mpr ⟨by omega,A,haf,hua⟩)
  exact Strong.sub (T := U) ⟨B,hb.stays_clean h.marks hcl (by omega)⟩ htu

theorem Paid.clean_through [Fintype α] (h : Paid d F M)
    (hl : ∀ A ∈ F, d-1 ≤ A.card) (ha : A ∈ F) (ha' : ClearOf M A)
    (hc : d ≤ A.card) : Through F A d := by
  let G := cleanPart F M
  have hs : G ⊆ F := fun _ hh => (clean_iff.mp hh).1
  have hv := subfamily_vc h.vc hs
  have hle : (lowFaces d G).card ≤ G.card := strong_card (fun _ ht => h.clean_strong hl ht)
  have hsub : G.shatterer ⊆ lowFaces d G := by
    intro S hS
    have hsh := mem_shatterer.mp hS
    exact low_iff.mpr ⟨hsh.card_le_vcDim.trans hv,hsh.exists_superset⟩
  have h1 := card_le_card_shatterer G
  have h2 := card_le_card hsub
  have he := eq_of_subset_of_card_le hsub (hle.trans h1)
  have hall : shadow d G ⊆ G.shatterer := by
    rw [he]
    intro S hS
    obtain ⟨hh,hx⟩ := mem_shadow.mp hS
    exact low_iff.mpr ⟨hh.le,hx⟩
  obtain ⟨T,B,ht,⟨hd,hb⟩,hh⟩ := extremal_through (by omega : G.card = G.shatterer.card)
    hv hall (clean_iff.mpr ⟨ha,ha'⟩) hc
  exact ⟨T,B,ht,⟨hd,fun P hp => hs (hb _ hp)⟩,hh⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.Paid.clean_through
