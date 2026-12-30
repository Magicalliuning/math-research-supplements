import NearRemoval

/-!
# Exact sections at a point outside the projection budget

In a marked Sauer equality in dimension two, suppose a marked point z
only occurs in sets of size at least three. If z meets any unmarked
point, all sets containing z come from the double section at z.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {U T : Finset α}
    {z : α}

def pointMarks (P : Finset (Finset α)) (U : Finset α) :=
  (usedPoints P \ U).image fun i => ({i} : Finset α)

theorem point_mark_mem : ({z} : Finset α) ∈ pointMarks P U ↔ z ∈ usedPoints P ∧ z ∉ U := by
  simp [pointMarks]

theorem marked_is_paid (hm : Marked P U) (hv : P.vcDim ≤ 2)
    (he : P.card = 1 + U.card + (shadow 2 P).card) :
    Paid 2 P (pointMarks P U) := by
  have hc (S : Finset α) (hs : S ∈ pointMarks P U) : S.card = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact card_singleton _
  have hmark : FaceMarks 2 P (pointMarks P U) := by
    refine ⟨fun S hs A ha h => eq_of_subset_of_card_le h ((hc A ha).trans (hc S hs).symm).le,
      fun S hs => (hc S hs).trans_lt (by decide),?_,?_,?_⟩
    · intro S hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨A,ha,hiA⟩ := mem_used.mp (mem_sdiff.mp hi).1
      exact ⟨A,ha,singleton_subset_iff.mpr hiA⟩
    · intro S hs A ha hsub
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      have h := (hm i (mem_sdiff.mp hi).2).1 A ha (singleton_subset_iff.mp hsub)
      intro heq
      rw [← heq,card_singleton] at h
      omega
    · intro S hs A ha B hb hA hB
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact (hm i (mem_sdiff.mp hi).2).2 A ha (singleton_subset_iff.mp hA)
        B hb (hB (singleton_subset_iff.mp hA)) hB
  refine ⟨hmark,hv,le_antisymm (face_marks_bound hv hmark) ?_⟩
  have hsub : lowFaces 2 P ⊆ insert ∅ ((usedPoints P).image fun i => ({i} : Finset α)) ∪
      shadow 2 P := by
    intro S hs
    obtain ⟨h,A,ha,hsa⟩ := low_iff.mp hs
    rcases h.eq_or_lt with h2 | h1
    · exact mem_union_right _ (mem_shadow.mpr ⟨h2,A,ha,hsa⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact mem_insert_of_mem (mem_image_of_mem _ (in_used ha (singleton_subset_iff.mp hsa)))
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have := (card_insert_le (∅ : Finset α) ((usedPoints P).image fun i => ({i} : Finset α))).trans
    (Nat.add_le_add_right card_image_le 1)
  have := card_sdiff_add_card_inter (usedPoints P) U
  have := card_le_card (inter_subset_right : usedPoints P ∩ U ⊆ U)
  rw [pointMarks,card_image_of_injective _ (by intro i j h; exact singleton_injective h)]
  omega

theorem paid_off_mark (hp : Paid 2 P (pointMarks P U))
    (hz : z ∈ usedPoints P) (hn : z ∉ U) (ht : T ∈ shadow 2 P) (hu : T ⊆ U) :
    (P.nonMemberSubfamily z).Shatters T := by
  have hc : ClearOf (pointMarks P U) T := by
    intro S hs hst
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact (mem_sdiff.mp hi).2 (hu (singleton_subset_iff.mp hst))
  obtain ⟨h2,hsub⟩ := mem_shadow.mp ht
  obtain ⟨B,hB⟩ := hp.strong hc (low_iff.mpr ⟨h2.le,hsub⟩)
  have hclean := hB.stays_clean hp.marks hc (by omega)
  intro R hr
  obtain ⟨hP,hfree⟩ := clean_iff.mp (hclean.2 R hr)
  refine ⟨_,mem_nonMemberSubfamily.mpr ⟨hP,fun h =>
    hfree _ (point_mark_mem.mpr ⟨hz,hn⟩) (singleton_subset_iff.mpr h)⟩,?_⟩
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun ⟨hit,h⟩ => h.resolve_left (fun hiB => disjoint_left.mp hB.1 hiB hit),
    fun hir => ⟨hr hir,Or.inr hir⟩⟩

theorem mark_double_subset (hm : Marked P U) :
    usedPoints (double z P) ⊆ U ∩ nbr z P := by
  intro i hi
  obtain ⟨A,hA,hiA⟩ := mem_used.mp hi
  obtain ⟨hzA,ha,hi⟩ := mem_double.mp hA
  refine mem_inter.mpr ⟨?_,mem_nbr.mpr ⟨fun e => hzA (e ▸ hiA),_,hi,mem_insert_self _ _,
    mem_insert_of_mem hiA⟩⟩
  by_contra hi'
  have he := (hm _ hi').2 A ha hiA _ hi (mem_insert_of_mem hiA) (subset_insert _ _)
  exact hzA (he.symm ▸ mem_insert_self _ _)

theorem mark_double_size (hm : Marked P U) (hv : P.vcDim ≤ 2)
    (he : P.card = 1 + U.card + (shadow 2 P).card) (hn : z ∉ U) :
    (double z P).card = (U ∩ nbr z P).card := by
  refine le_antisymm (hm.double_bound hv hn) ?_
  have h1 := marked_bound (hm.project z) (project_vc hv z)
  have h2 := card_union_add_card_inter U (nbr z P)
  have h3 := pair_count z P
  have h4 := section_count z P
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.marked_is_paid
#print axioms VCShadow.Sections.paid_off_mark
