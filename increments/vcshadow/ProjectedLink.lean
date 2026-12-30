import BoundaryMark

/-!
# The VC-two part of a projection

Every VC-two subfamily of a one-coordinate projection of an
antichain of minimum size three has at most as many members as
the original pair shadow. The original VC dimension is unrestricted.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x y : α} {T B : Finset α}

theorem mark_project_ac (hac : IsAC F) (hl : Large 2 F) (x : α) :
    Marked (project x F) (nbr x F) := by
  have hm : Marked F ∅ := by
    intro z _
    exact ⟨fun A ha _ => (show 2 ≤ 2+1 by decide).trans (hl A ha),
      fun A ha _ B hb _ => hac A ha B hb⟩
  simpa only [empty_union] using hm.project x

theorem no_project_square (hac : IsAC F) (hs : G ⊆ project x F)
    (ht : T.card = 2) : ¬ Strong G T := by
  rintro ⟨A,hd,ha⟩
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
  have hi : i ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
  have hj : j ∉ A := fun h => disjoint_left.mp hd h (mem_insert_of_mem (mem_singleton_self _))
  have h0 := hs (ha ∅ (empty_subset _))
  rw [union_empty] at h0
  have h1 := hs (ha {i} (singleton_subset_iff.mpr (mem_insert_self _ _)))
  exact no_long_chain hac x _ h0 _ h1 _ (hs (ha _ Subset.rfl))
    ⟨subset_union_left,fun h => hi (h (mem_union_right _ (mem_singleton_self _)))⟩
    ⟨union_subset_union Subset.rfl (singleton_subset_iff.mpr (mem_insert_self _ _)),fun h => by
      have hh := h (mem_union_right _ (mem_insert_of_mem (mem_singleton_self j)))
      simp [hj,hij.symm] at hh⟩

theorem projected_pair_bound [Fintype α] (hac : IsAC F) (hl : Large 2 F)
    (hs : G ⊆ project x F) (hv : G.vcDim ≤ 2) :
    G.card ≤ (shadow 2 F).card := by
  by_cases hgf : G ⊆ F
  · rcases G.eq_empty_or_nonempty with rfl | hg
    · simp
    exact (dimension_two_shadow hg (hac.subfamily hgf) hv (hl.subfamily hgf)).1.trans
      (card_le_card (shadow_mono hgf))
  obtain ⟨A,ha⟩ := sdiff_nonempty.mpr hgf
  obtain ⟨haG,haF⟩ := mem_sdiff.mp ha
  obtain ⟨hxa,ha'⟩ := mem_project.mp (hs haG)
  have hmem := ha'.resolve_left haF
  have h2 : 2 ≤ A.card := by
    have h := hl _ hmem
    rw [card_insert_of_notMem hxa] at h
    omega
  have hsub : A ⊆ nbr x F := fun i hi => mem_nbr.mpr
    ⟨fun he => hxa (he ▸ hi),_,hmem,mem_insert_self _ _,mem_insert_of_mem hi⟩
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq h2
  have hm : Marked G (nbr x F) := by
    intro z hz
    obtain ⟨h1,h2'⟩ := mark_project_ac hac hl x z hz
    exact ⟨fun A ha => h1 A (hs ha),fun A ha hza B hb => h2' A (hs ha) hza B (hs hb)⟩
  have hstrict : G.card < 1 + (nbr x F).card + (shadow 2 G).card := by
    refine lt_of_le_of_ne (marked_bound hm hv) ?_
    intro he
    have hp := marked_is_paid hm hv he
    refine no_project_square hac hs hc (hp.strong ?_ (low_iff.mpr ⟨hc.le,A,haG,hS⟩))
    intro R hr hrs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_sdiff.mp hi).2 (hsub (hS (singleton_subset_iff.mp hrs)))
  have := pair_count x F
  have := card_le_card (shadow_mono (d := 2) hs)
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.projected_pair_bound
