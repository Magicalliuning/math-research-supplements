import WidthSupport

/-!
# Saturating the projected shadow requires the entire bottom level

An arbitrary antichain extracted from the one-coordinate projection
may include sets of size exactly d. Remove them before applying the
smaller problem. They charge disjoint shadow faces.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F C : Finset (Finset α)}
    {x : α} {d : ℕ}

theorem Least.saturated_floor (h : Least d F) (hx : x ∈ usedPoints F)
    (hc : C ⊆ project x F) (hac : IsAC C)
    (hcount : (shadow d (project x F)).card ≤ C.card) :
    C = shadow d (project x F) := by
  let G := C.filter (fun A => d < A.card)
  have hg : G ⊆ C := filter_subset _ _
  have hk : C \ G ⊆ shadow d (project x F) := by
    intro B hb
    obtain ⟨hB,hn⟩ := mem_sdiff.mp hb
    have he : B.card = d := le_antisymm
      (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hB,hh⟩))
      (projected_size h.large x (hc hB))
    exact mem_shadow.mpr ⟨he,B,hc hB,Subset.rfl⟩
  rcases G.eq_empty_or_nonempty with he | hn
  · rw [he,sdiff_empty] at hk
    exact eq_of_subset_of_card_le hk hcount
  have hd : Disjoint (C \ G) (shadow d G) := by
    refine disjoint_left.mpr ?_
    intro A ha hh
    obtain ⟨_,B,hb,hab⟩ := mem_shadow.mp hh
    exact (mem_sdiff.mp ha).2 ((hac A (mem_sdiff.mp ha).1 B (hg hb) hab).symm ▸ hb)
  have hle := card_le_card (union_subset hk (shadow_mono (hg.trans hc)))
  rw [card_union_of_disjoint hd] at hle
  have hsize := card_sdiff_add_card_eq_card hg
  have hl : Large d G := fun _ ha => (mem_filter.mp ha).2
  have hL := h.projected_layer hx (hg.trans hc) hn (hac.subfamily hg) hl (by omega)
  have hC : Layer d C := by
    obtain ⟨r,Q,hr,hq,he⟩ := hL
    exact ⟨r,Q,hr,hq,eq_of_layer_subset hac (subfamily_vc (project_vc h.vc x) hc)
      hr hq (he ▸ hg)⟩
  have heq := eq_of_subset_of_card_le (shadow_mono (d := d) hc)
    (hcount.trans (layer_eq_card hC).le)
  exact (no_projected_layer h.toResidualFamily hx hc hC heq.symm.subset).elim

omit [Fintype α] in
theorem complete_floor_link (ha : IsAC F) (hl : Large d F)
    (hfloor : shadow d (project x F) ⊆ project x F) :
    F.memberSubfamily x = shadow d (project x F) := by
  have hsub : shadow d (project x F) ⊆ F.memberSubfamily x := by
    intro B hb
    obtain ⟨hn,hh⟩ := mem_project.mp (hfloor hb)
    refine mem_memberSubfamily.mpr ⟨hh.resolve_left ?_,hn⟩
    intro he
    have := hl _ he
    have := (mem_shadow.mp hb).1
    omega
  refine Subset.antisymm ?_ hsub
  intro B hb
  have hp : B ∈ project x F := mem_project.mpr
    ⟨(mem_memberSubfamily.mp hb).2,Or.inr (mem_memberSubfamily.mp hb).1⟩
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (projected_size hl x hp)
  have hT := mem_shadow.mpr ⟨hc,B,hp,ht⟩
  exact (link_ac ha x _ (hsub hT) _ hb ht) ▸ hT

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.saturated_floor
#print axioms VCShadow.Descent.complete_floor_link
