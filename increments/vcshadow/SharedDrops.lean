import TwoExtra

/-! Simultaneous witnesses for two omitted points at the d+3 threshold. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F L : Finset (Finset α)}
  {d : ℕ} {B C D : Finset α} {x : α}

def FixedDifferences (L : Finset (Finset α)) : Prop :=
  ∀ B ∈ L, ∀ C ∈ L, 2 ≤ (B \ C).card → ∀ D ∈ L, D ≠ C → B \ C ⊆ D

theorem Tight.fixed_differences [Fintype α] (ht : Tight d F) (hd : 1 ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hk : (larger d F).card ≤ d+3) : FixedDifferences (larger d F) := by
  classical
  intro B hb C hc hbc D hD hDC x hx
  by_contra hxd
  obtain ⟨hxb,hxc⟩ := mem_sdiff.mp hx
  obtain ⟨hbf,hbl⟩ := mem_filter.mp hb
  have hne : C ≠ B := fun h => hxc (h.symm ▸ hxb)
  have hDB : D ≠ B := fun h => hxd (h.symm ▸ hxb)
  let K := (((larger d F).erase B).erase C).erase D
  have hchoice (R : K) : ∃ i ∈ B, i ∉ R.val := by
    obtain ⟨hn,hr⟩ := mem_erase.mp (mem_erase.mp (mem_erase.mp R.property).2).2
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr
      (fun h => hn (hac B hbf _ (mem_filter.mp hr).1 h).symm)
    exact ⟨i,mem_sdiff.mp hi⟩
  choose f hf hn using hchoice
  have hs : univ.image f ⊆ B := by
    intro i hi
    obtain ⟨R,_,rfl⟩ := mem_image.mp hi
    exact hf R
  have hcount : (univ.image f).card ≤ d := card_image_le.trans (by
    rw [card_univ,Fintype.card_coe]
    have h1 := card_erase_add_one hb
    have h2 := card_erase_add_one (show C ∈ (larger d F).erase B from mem_erase.mpr ⟨hne,hc⟩)
    have h3 : K.card + 1 = (((larger d F).erase B).erase C).card :=
      card_erase_add_one (mem_erase.mpr ⟨hDC,mem_erase.mpr ⟨hDB,hD⟩⟩)
    omega)
  obtain ⟨W,hxw,hw,hwc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by simp) hbc
  have hle := card_union_le W (univ.image f)
  obtain ⟨U,hwu,hu,huc⟩ := exists_subsuperset_card_eq
    (union_subset (hw.trans sdiff_subset) hs) (by omega : (W ∪ univ.image f).card ≤ d+2) hbl
  have hint : (U ∩ C).card ≤ d := by
    have hsub : W ⊆ U \ C :=
      subset_sdiff.mpr ⟨subset_union_left.trans hwu,(subset_sdiff.mp hw).2⟩
    have := card_le_card hsub
    have := card_sdiff_add_card_inter U C
    omega
  have hp (A : Finset α) (ha : A ∈ F) (hua : U ⊆ A) : A = B := by
    by_contra hno
    have hxa := hua (hwu (mem_union_left _ (hxw (mem_singleton_self x))))
    have hca : A ≠ C := fun h => hxc (h ▸ hxa)
    have hda : A ≠ D := fun h => hxd (h ▸ hxa)
    have hsize := card_le_card hua
    let R : K := ⟨A,mem_erase.mpr ⟨hda,mem_erase.mpr ⟨hca,mem_erase.mpr
      ⟨hno,mem_filter.mpr ⟨ha,by omega⟩⟩⟩⟩⟩
    exact hn R (hua (hwu (mem_union_right _ (mem_image_of_mem f (mem_univ R)))))
  have := ht.two_from_other hd hac hv hl hbf hu huc hp hc hint
  omega

theorem FixedDifferences.const (h : FixedDifferences L) (hb : B ∈ L)
    (hc : C ∈ L) (hbc : 2 ≤ (B \ C).card) (hd : D ∈ L) (hn : D ≠ C) :
    D \ C = B \ C := by
  have h1 : B \ C ⊆ D \ C :=
    subset_sdiff.mpr ⟨h B hb C hc hbc D hd hn,disjoint_sdiff.symm⟩
  have hnB : B ≠ C := by
    rintro rfl
    simp at hbc
  exact Subset.antisymm (subset_sdiff.mpr ⟨h D hd C hc (hbc.trans (card_le_card h1))
    B hb hnB,disjoint_sdiff.symm⟩) h1

end VCShadow
