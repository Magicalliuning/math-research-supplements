import DegreeObstruction

/-! A cone over the complement of a 2-regular graph cannot have gap one. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {z : α}

def missed (F : Finset (Finset α)) (z a : α) := nbr z F \ insert a (nbr a F)

theorem no_two_missing (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : Universal F z)
    (hcount : 5 ≤ (nbr z F).card)
    (hmiss : ∀ a ∈ nbr z F, (missed F z a).card = 2) : False := by
  obtain ⟨a,ha,hall⟩ := near_graph_obstruction hac hv hl hgap hz (by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (missed F z a).card by rw [hmiss _ ha];decide)
  obtain ⟨hwz,hwn⟩ := mem_sdiff.mp hw
  simp only [mem_insert,not_or] at hwn
  have hcl := hall w hwz (Ne.symm hwn.1) hwn.2
  have haw : a ∈ missed F z w :=
    mem_sdiff.mpr ⟨ha,fun hh => (mem_insert.mp hh).elim (Ne.symm hwn.1)
      (fun h => hwn.2 (nbr_symm.mp h))⟩
  have haux : nbr z F ⊆ insert w (missed F z w ∪ common z w F) := by
    intro i hi
    by_cases he : i = w
    · exact mem_insert.mpr (Or.inl he)
    apply mem_insert_of_mem
    by_cases h : i ∈ nbr w F
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,by simp [he,h]⟩)
  have hsize : 2 ≤ (common z w F).card := by
    have h1 := (card_le_card haux).trans (card_insert_le _ _)
    have h2 := card_union_le (missed F z w) (common z w F)
    have := hmiss _ hwz
    omega
  have hsub : common z w F ⊆ missed F z a := by
    intro t ht
    obtain ⟨htz,htw⟩ := mem_inter.mp ht
    have hm : missed F z t ⊆ missed F z w := by
      intro i hi
      obtain ⟨hiz,hin⟩ := mem_sdiff.mp hi
      have hiw : i ≠ w := fun e => hin (mem_insert_of_mem (e.symm ▸ nbr_symm.mp htw))
      refine mem_sdiff.mpr ⟨hiz,?_⟩
      intro h
      have hi' := (mem_insert.mp h).resolve_left hiw
      by_cases he : i = t
      · exact hin (mem_insert.mpr (Or.inl he))
      exact hin (mem_insert_of_mem (hcl _ ht _ (mem_inter.mpr ⟨hiz,hi'⟩) he))
    have heq := eq_of_subset_of_card_le hm (by rw [hmiss _ hwz,hmiss _ htz])
    have ha' : a ∈ missed F z t := heq.symm ▸ haw
    have hn := (mem_sdiff.mp ha').2
    exact mem_sdiff.mpr ⟨htz,fun hh => hn ((mem_insert.mp hh).elim
      (fun e => mem_insert.mpr (Or.inl e.symm)) (fun h => mem_insert_of_mem (nbr_symm.mp h)))⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [hmiss _ ha]; exact hsize)
  have hwc : w ∈ common z w F := heq.symm ▸ hw
  exact (mem_nbr.mp (mem_inter.mp hwc).2).1 rfl

end VCShadow.Sections
#print axioms VCShadow.Sections.no_two_missing
