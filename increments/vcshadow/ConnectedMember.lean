import ExchangeSpace

/-!
# A connected graph of exact pairs on one member suffices

An edge across each split of B supplies the corresponding lifts of
every candidate set that meets B without containing it.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {B Q : Finset α} {x y : α}

def ConnectedOn (B : Finset α) (E : α → α → Prop) : Prop :=
  ∀ C ⊂ B, C.Nonempty → ∃ x ∈ C, ∃ y ∈ B \ C, E x y

theorem ConnectedOn.start {E : α → α → Prop} (h : ConnectedOn B E) (hb : 2 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, E x y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have hs : ({x} : Finset α) ⊂ B :=
    ⟨singleton_subset_iff.mpr hx,fun hh => by
      have h1 := card_le_card hh;rw [card_singleton] at h1;omega⟩
  obtain ⟨z,hz,w,hw,he⟩ := h _ hs (singleton_nonempty _)
  exact ⟨z,hs.1 hz,w,(mem_sdiff.mp hw).1,he⟩

theorem connected_space (h : ConnectedOn B (ExactSwap k F)) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (hb : B ∈ F)
    (hx : x ∈ B) (hy : y ∈ B) (he : ExactSwap k F x y) :
    ∀ z ∈ B, ∀ w ∈ B, ExactSwap k F z w → space F z w = space F x y := by
  classical
  let C := B.filter fun z => ∃ t ∈ B, ExactSwap k F z t ∧ space F z t = space F x y
  have hxC : x ∈ C := mem_filter.mpr ⟨hx,y,hy,he,rfl⟩
  have good (z : α) (hz : z ∈ C) (w : α) (hw : w ∈ B) (hzw : ExactSwap k F z w) :
      space F z w = space F x y := by
    obtain ⟨hzb,t,ht,he',heq⟩ := mem_filter.mp hz
    exact (space_eq hzw he' hk hac hl hb hzb hw ht).trans heq
  have hfull : B ⊆ C := by
    by_contra hn
    obtain ⟨z,hz,w,hw,hzw⟩ := h C ⟨filter_subset _ _,hn⟩ ⟨x,hxC⟩
    obtain ⟨hwb,hwc⟩ := mem_sdiff.mp hw
    exact hwc (mem_filter.mpr ⟨hwb,z,(mem_filter.mp hz).1,exact_symm hac hzw,
      (space_symm hac w z).trans (good z hz w hwb hzw)⟩)
  exact fun z hz => good z (hfull hz)

theorem connected_truncated (h : ConnectedOn B (ExactSwap k F)) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (hb : B ∈ F) :
    ∃ r Q, Truncated (k+1) r F B Q := by
  have hbc := hl B hb
  obtain ⟨x,hx,y,hy,he⟩ := h.start (by omega)
  let Q := space F x y
  obtain ⟨s,hs,hq,ht⟩ := space_size he hac
  change Q.card = s+k+2 at hq
  have hBQ := inside_space he hk hl hb hx hy
  have hle := exchange_rank he hk hac hl hb hx hy ht
  refine ⟨s+1,Q,hb,hbc,hle,by omega,hBQ,?_⟩
  intro U hu hno
  obtain ⟨huq,huc⟩ := mem_powersetCard.mp hu
  have hbu : (B ∩ U).Nonempty := by
    have hsum := card_union_add_card_inter B U
    have hmax := card_le_card (union_subset (show B ⊆ Q from hBQ) huq)
    exact card_pos.mp (by omega)
  have hss : B ∩ U ⊂ B := ⟨inter_subset_left,fun hh => hno (hh.trans inter_subset_right)⟩
  obtain ⟨z,hz,w,hw,hzw⟩ := h _ hss hbu
  obtain ⟨hzb,hzu⟩ := mem_inter.mp hz
  obtain ⟨hwb,hwn⟩ := mem_sdiff.mp hw
  have hwu : w ∉ U := fun hh => hwn (mem_inter.mpr ⟨hwb,hh⟩)
  have hspace : space F z w = Q := connected_space h hk hac hl hb hx hy he z hzb w hwb hzw
  obtain ⟨t,_,htc,hD⟩ := space_size hzw hac
  rw [hspace] at htc hD
  have hh : U.erase z ∈ twins z w F := by
    rw [hD,mem_powersetCard]
    exact ⟨subset_erase.mpr ⟨erase_subset_erase _ huq,fun hw' => hwu (mem_erase.mp hw').2⟩,
      by rw [card_erase_of_mem hzu];omega⟩
  have hf := (twins_lift hac hh).2.2.1
  rwa [insert_erase hzu] at hf

theorem connected_shadow [Fintype α] (h : ConnectedOn B (ExactSwap k F)) (hk : 1 ≤ k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hb : B ∈ F) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  obtain ⟨_,_,hh⟩ := connected_truncated h hk hac hl hb
  exact hh.classify (by omega) hac hv hl

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.connected_truncated
#print axioms VCShadow.FieldProof.connected_shadow
