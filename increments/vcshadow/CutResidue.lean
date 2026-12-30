import ClassProfile

/-!
# Testing the shadow of the selected projected antichain

A selected antichain can itself be extremal. Its d-sets are treated
separately. In the other equality case its full layer must contain
every positive tail and hence have just one positive rank.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F C : Finset (Finset α)}
    {x : α} {A Q : Finset α} {d r : ℕ}

theorem positive_in_layer (ha : IsAC F) (hv : F.vcDim ≤ d) (hr : d < r)
    (hq : Q.card = r+d) (hsub : Q.powersetCard r ⊆ project x F) :
    F.memberSubfamily x ⊆ Q.powersetCard r := by
  intro V hv'
  obtain ⟨hV,hn⟩ := mem_memberSubfamily.mp hv'
  have hp : V ∈ project x F := mem_project.mpr ⟨hn,Or.inr hV⟩
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (layer_meet (project_vc hv x) hr hq hsub hp)
  have hm := mem_powersetCard.mpr ⟨hu.trans inter_subset_left,hc⟩
  have huv := hu.trans inter_subset_right
  obtain ⟨hxU,hh⟩ := mem_project.mp (hsub hm)
  have hxu := hh.resolve_left (fun h => no_reverse ha hv' (mem_nonMemberSubfamily.mpr ⟨h,hxU⟩) huv)
  exact (link_ac ha x _ (mem_memberSubfamily.mpr ⟨hxu,hxU⟩) _ hv' huv) ▸ hm

theorem Least.selected_extremal [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (hc : C ⊆ project x F) (hac : IsAC C) (hcount : (shadow d C).card ≤ C.card) :
    (∀ V ∈ C, V.card = d) ∨ (Layer d C ∧ F.memberSubfamily x ⊆ C) := by
  by_cases he : ∀ V ∈ C, V.card = d
  · exact Or.inl he
  push Not at he
  obtain ⟨V,hv,hv'⟩ := he
  let G := C.filter fun A => d < A.card
  have hg : G ⊆ C := filter_subset _ _
  have hn : G.Nonempty := ⟨V,mem_filter.mpr ⟨hv,
    lt_of_le_of_ne (projected_size h.large x (hc hv)) hv'.symm⟩⟩
  have hk : C \ G ⊆ shadow d C := by
    intro B hb
    obtain ⟨hB,hno⟩ := mem_sdiff.mp hb
    have heq : B.card = d := le_antisymm
      (le_of_not_gt fun hh => hno (mem_filter.mpr ⟨hB,hh⟩)) (projected_size h.large x (hc hB))
    exact mem_shadow.mpr ⟨heq,B,hB,Subset.rfl⟩
  have hd : Disjoint (C \ G) (shadow d G) := by
    refine disjoint_left.mpr ?_
    intro A ha hh
    obtain ⟨_,B,hb,hab⟩ := mem_shadow.mp hh
    exact (mem_sdiff.mp ha).2 ((hac A (mem_sdiff.mp ha).1 B (hg hb) hab).symm ▸ hb)
  have hle := card_le_card (union_subset hk (shadow_mono hg))
  rw [card_union_of_disjoint hd] at hle
  have hsize := card_sdiff_add_card_eq_card hg
  have hl : Large d G := fun _ ha => (mem_filter.mp ha).2
  obtain ⟨s,W,hs,hw,hG⟩ := h.projected_layer hx (hg.trans hc) hn
    (hac.subfamily hg) hl (by omega)
  have hC := eq_of_layer_subset hac (subfamily_vc (project_vc h.vc x) hc)
    hs hw (hG ▸ hg)
  refine Or.inr ⟨⟨s,W,hs,hw,hC⟩,?_⟩
  rw [hC]
  exact positive_in_layer h.ac h.vc hs hw (hC ▸ hc)

theorem Least.selected_count [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (hc : C ⊆ project x F) (hac : IsAC C) : C.card ≤ (shadow d C).card := by
  by_contra! hlt
  rcases h.selected_extremal hx hc hac hlt.le with hsmall | ⟨hL,_⟩
  · have hs : C ⊆ shadow d C := fun U hu => mem_shadow.mpr ⟨hsmall _ hu,U,hu,Subset.rfl⟩
    exact hlt.not_ge (card_le_card hs)
  exact hlt.ne (layer_eq_card hL).symm

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.selected_extremal
#print axioms VCShadow.Descent.Least.selected_count
