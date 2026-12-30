import DropRows

/-! A simultaneous shortening cannot turn a tight family into a layer.
The actual shadow would be unchanged. A second subset of the shortened
row's original member, chosen through the deleted point, then violates
incomparability. -/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {A B Q T : Finset α} {d : ℕ}

theorem unaltered (ha : A ∈ lower F x G) (hx : x ∈ A) : A ∈ F ∧ A ∉ G := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
  by_cases hh : B ∈ G
  · rw [dropAt,if_pos hh] at hx
    exact (notMem_erase _ _ hx).elim
  rw [dropAt,if_neg hh]
  exact ⟨hb,hh⟩

theorem support_from_shadow (hd : 1 ≤ d) (hl : Large d F) (hs : shadow d F ⊆ shadow d G) :
    usedPoints F ⊆ usedPoints G := by
  intro i hi
  obtain ⟨A,ha,hia⟩ := mem_used.mp hi
  obtain ⟨T,hit,hta,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hia)
    (show ({i} : Finset α).card ≤ d by rw [card_singleton];exact hd) (by have := hl _ ha;omega)
  obtain ⟨_,B,hb,htb⟩ := mem_shadow.mp (hs (mem_shadow.mpr ⟨hc,A,ha,hta⟩))
  exact in_used hb (htb (singleton_subset_iff.mp hit))

theorem Selection.no_layer (h : Selection F x G) (ht : Tight d F) (hd : 1 ≤ d)
    (hac : IsAC F) (hl : Large d F) : ¬ Layer d (lower F x G) := by
  intro hL
  have he := layer_eq_card hL
  rw [h.count hac,ht.equal] at he
  have heq := eq_of_subset_of_card_le (lower_shadow F G x d) he.le
  obtain ⟨r,Q,hr,hq,hf⟩ := hL
  have hu := support_from_shadow hd hl heq.symm.subset
  rw [hf,layer_points hr hq] at hu
  obtain ⟨C,hc⟩ := h.ne
  have hxc := (h.free _ hc).1
  have hc' := h.sub hc
  have htail : C.erase x ∈ lower F x G :=
    mem_image.mpr ⟨C,hc',by rw [dropAt,if_pos hc]⟩
  have hcr := (mem_powersetCard.mp (hf.subset htail)).2
  rw [card_erase_of_mem hxc] at hcr
  obtain ⟨U,hxu,huc,hus⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hxc)
    (show ({x} : Finset α).card ≤ r by rw [card_singleton];omega) (by omega)
  have hu' : U ∈ lower F x G := hf.symm.subset
    (mem_powersetCard.mpr ⟨huc.trans ((in_used hc').trans hu),hus⟩)
  obtain ⟨huF,huG⟩ := unaltered hu' (singleton_subset_iff.mp hxu)
  exact huG ((hac _ huF _ hc' huc).symm ▸ hc)

end VCShadow.Descent
#print axioms VCShadow.Descent.Selection.no_layer
