import NarrowSections

/-!
# A bound from overlap across a single coordinate

A VC-three antichain of minimum size three has a stronger bound than
the sum of its pair and triple shadows. One may subtract, up to one
unit, all triples containing any specified point.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)} {U : Finset α} {x y : α}

theorem marked_three (hm : Marked P U) (hv : P.vcDim ≤ 3) :
    P.card ≤ 1 + U.card + (shadow 2 P).card + (shadow 3 P).card := by
  have hc (S : Finset α) (hs : S ∈ pointMarks P U) : S.card = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact card_singleton _
  have hmark : FaceMarks 3 P (pointMarks P U) := by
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
  let R := (usedPoints P).image fun i => ({i} : Finset α)
  have hs : lowFaces 3 P ⊆ insert ∅ R ∪ shadow 2 P ∪ shadow 3 P := by
    intro S hS
    obtain ⟨h,A,ha,hsa⟩ := low_iff.mp hS
    rcases h.eq_or_lt with h3 | h
    · exact mem_union_right _ (mem_shadow.mpr ⟨h3,A,ha,hsa⟩)
    apply mem_union_left
    by_cases hc2 : S.card = 2
    · exact mem_union_right _ (mem_shadow.mpr ⟨hc2,A,ha,hsa⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact mem_insert_of_mem (mem_image_of_mem _ (in_used ha (singleton_subset_iff.mp hsa)))
  have h1 := ((face_marks_bound hv hmark).trans (card_le_card hs)).trans (card_union_le _ _)
  have h2 := card_union_le (insert ∅ R) (shadow 2 P)
  have h3 := card_insert_le (∅ : Finset α) R
  have h4 : R.card ≤ (usedPoints P).card := card_image_le
  have := card_sdiff_add_card_inter (usedPoints P) U
  have := card_le_card (inter_subset_right : usedPoints P ∩ U ⊆ U)
  rw [pointMarks,card_image_of_injective _ (by intro i j h; exact singleton_injective h)] at h1
  omega

theorem mixed_shadow_three (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 2 F) (y : α) :
    F.card + (shadow 2 (F.memberSubfamily y)).card ≤
      1 + (shadow 2 F).card + (shadow 3 F).card := by
  have h := marked_three (mark_project_ac hac hl y) (project_vc hv y)
  rw [ac_project hac] at h
  have := pair_count y F
  have hs : (shadow 2 (F.memberSubfamily y)).card + (shadow 3 (project y F)).card =
      (shadow 3 F).card := split_shadow F 2 y
  omega

theorem point_surplus (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 3 F)
    (hbad : (shadow 3 F).card ≤ F.card) (x y : α) :
    (shadow 2 ((F.memberSubfamily x).memberSubfamily y)).card +
      (shadow 3 (F.nonMemberSubfamily x) \ shadow 3 (F.memberSubfamily x)).card ≤
      (F.nonMemberSubfamily x).card + 1 := by
  have he := mixed_shadow_three (link_ac hac x)
    (subfamily_vc (project_vc hv x) (member_below_alt _ _)) (link_rank hl x) y
  have hu : shadow 3 (project x F) =
      shadow 3 (F.nonMemberSubfamily x) ∪ shadow 3 (F.memberSubfamily x) := by
    ext T
    rw [mem_union,mem_shadow,mem_shadow,mem_shadow]
    constructor
    · rintro ⟨hc,A,ha,hs⟩
      obtain ⟨hn,hh⟩ := mem_project.mp ha
      exact hh.elim
        (fun h => Or.inl ⟨hc,A,mem_nonMemberSubfamily.mpr ⟨h,hn⟩,hs⟩)
        (fun h => Or.inr ⟨hc,A,mem_memberSubfamily.mpr ⟨h,hn⟩,hs⟩)
    rintro (⟨hc,A,ha,hs⟩|⟨hc,A,ha,hs⟩)
    · exact ⟨hc,A,omit_project F x ha,hs⟩
    exact ⟨hc,A,member_below_alt F x ha,hs⟩
  have h1 := card_memberSubfamily_add_card_nonMemberSubfamily x F
  have h2 : (shadow 2 (F.memberSubfamily x)).card + (shadow 3 (project x F)).card =
      (shadow 3 F).card := split_shadow F 2 x
  rw [hu] at h2
  have := card_union_add_card_inter (shadow 3 (F.nonMemberSubfamily x))
    (shadow 3 (F.memberSubfamily x))
  have := card_sdiff_add_card_inter (shadow 3 (F.nonMemberSubfamily x))
    (shadow 3 (F.memberSubfamily x))
  omega
where
  member_below_alt (G : Finset (Finset α)) (i : α) : G.memberSubfamily i ⊆ project i G :=
    fun _ h => mem_project.mpr ⟨(mem_memberSubfamily.mp h).2,Or.inr (mem_memberSubfamily.mp h).1⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.mixed_shadow_three
#print axioms VCShadow.Sections.point_surplus
