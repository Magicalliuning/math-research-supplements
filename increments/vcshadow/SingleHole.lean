import ContainerSize

/-!
# A pair missing one third point: a quantitative exchange test
All bounds use the actual support. Only the two links at the specified
endpoints are needed for the upper estimate on the missing degrees.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z a b : α} {m : ℕ}

open Classical in
noncomputable def missingLink (F : Finset (Finset α)) (x a : α) :=
  (usedPoints F).filter fun b => b ≠ x ∧ b ≠ a ∧ Hole F x a b

theorem hole_iff (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    Hole F x y z ↔ ({x,y,z} : Finset α) ∉ shadow 3 F := by
  unfold Hole
  rw [mem_shadow,card_insert_of_notMem (show x ∉ ({y,z} : Finset α) by simp [hxy,hzx.symm]),
    card_pair hzy.symm]
  simp only [insert_subset_iff,singleton_subset_iff,true_and]

theorem in_missing :
    b ∈ missingLink F x a ↔ b ∈ usedPoints F ∧ b ≠ x ∧ b ≠ a ∧ Hole F x a b := by
  classical
  exact mem_filter

theorem pair_rest_iff : a ∈ rest x y F ↔ a ∈ usedPoints F ∧ a ≠ x ∧ a ≠ y := by
  simp only [rest,mem_erase]
  tauto

theorem single_allowance (hxy : x ≠ y) (h : missingLink F x y = {z}) :
    (allowance 3 F x y).card ≤ 2 := by
  have hs : allowance 3 F x y ⊆ ({∅,{z}} : Finset (Finset α)) := by
    intro T ht
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
    obtain ⟨hc,A,ha,hsa⟩ := low_iff.mp ht'
    rcases T.eq_empty_or_nonempty with he | hne
    · exact mem_insert.mpr (Or.inl he)
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have hh := singleton_subset_iff.mp hsa
    simp only [mem_erase] at hh
    obtain ⟨hiy,hix,hib⟩ := hh
    have hi : i ∈ missingLink F x y := by
      refine in_missing.mpr ⟨in_used hb hib,hix,hiy,(hole_iff hxy hix hiy).mpr ?_⟩
      intro hmem
      apply hn
      have hnx : x ∉ ({y,i} : Finset α) := by simp [hxy,hix.symm]
      exact in_cut.mpr ⟨{x,y,i},hmem,by
        rw [erase_insert hnx,erase_insert (show y ∉ ({i} : Finset α) by simp [hiy.symm])]⟩
    rw [h,mem_singleton] at hi
    rw [hi]
    exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hs).trans card_le_two

theorem exchange_inside (S : Finset α) (hs : S ∈ twins x y (shadow 3 F)) :
    S ⊆ rest x y F := by
  obtain ⟨hx,hy,hx',_⟩ := twins_lift (shadow_ac _ _) hs
  obtain ⟨_,A,ha,hA⟩ := mem_shadow.mp hx'
  intro i hi
  exact pair_rest_iff.mpr ⟨in_used ha (hA (mem_insert_of_mem hi)),fun e => hx (e ▸ hi),
    fun e => hy (e ▸ hi)⟩

theorem exchange_misses (hxy : x ≠ y) (ha : a ∈ rest x y F) :
    absentNbr (twins x y (shadow 3 F)) (rest x y F) a ⊆
      missingLink F x a ∪ missingLink F y a := by
  intro b hb
  obtain ⟨haq,hax,hay⟩ := pair_rest_iff.mp ha
  obtain ⟨hbr,hba,hn⟩ := mem_filter.mp hb
  obtain ⟨hbq,hbx,hby⟩ := pair_rest_iff.mp hbr
  by_cases hx : Hole F x a b
  · exact mem_union_left _ (in_missing.mpr ⟨hbq,hbx,hba,hx⟩)
  · refine mem_union_right _ (in_missing.mpr ⟨hbq,hby,hba,?_⟩)
    by_contra hy
    exact hn ((swap_pair_iff hxy hax hay hbx hby hba.symm).mpr ⟨hx,hy⟩)

theorem exchange_nonempty (h : MissingOne F (usedPoints F)) (hxy : x ≠ y)
    (hx : x ∈ usedPoints F) (hu : missingLink F x y = {z})
    (ha : a ∈ rest x y F) (haz : a ≠ z) :
    (absentNbr (twins x y (shadow 3 F)) (rest x y F) a).Nonempty := by
  obtain ⟨haq,hax,hay⟩ := pair_rest_iff.mp ha
  obtain ⟨b,hbq,hbx,hba,hhole⟩ := h x hx a haq hax.symm
  have hby : b ≠ y := by
    intro he
    subst b
    exact haz (mem_singleton.mp (show a ∈ ({z} : Finset α) from
      hu ▸ in_missing.mpr ⟨haq,hax,hay,hhole.end_swap⟩))
  exact ⟨b,mem_filter.mpr ⟨pair_rest_iff.mpr ⟨hbq,hbx,hby⟩,hba,fun he =>
    ((swap_pair_iff hxy hax hay hbx hby hba.symm).mp he).1 hhole⟩⟩

end VCShadow.Sections
