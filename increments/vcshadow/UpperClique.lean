import ExtraProjection

/-! At the next threshold a minimal obstruction has adjacent larger members. -/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {B C U : Finset α} {d : ℕ}

/-- Insist that the private face contains two points outside C. -/
theorem private_separated (hac : IsAC F) (hb : B ∈ larger d F) (hc : C ∈ larger d F)
    (hk : (larger d F).card ≤ d+2) (hbc : 2 ≤ (B \ C).card) :
    ∃ U ⊆ B, U.card = d+2 ∧ (∀ A ∈ F, U ⊆ A → A = B) ∧ (U ∩ C).card ≤ d := by
  classical
  obtain ⟨hbf,hbl⟩ := mem_filter.mp hb
  have hne : C ≠ B := by
    rintro rfl
    simp at hbc
  let D := ((larger d F).erase B).erase C
  have hchoice (R : D) : ∃ x ∈ B, x ∉ R.val := by
    obtain ⟨hn,hr⟩ := mem_erase.mp (mem_erase.mp R.property).2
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
    unfold D
    have h1 := card_erase_add_one hb
    have h2 := card_erase_add_one (show C ∈ (larger d F).erase B from mem_erase.mpr ⟨hne,hc⟩)
    omega)
  obtain ⟨W,_,hw,hwc⟩ := exists_subsuperset_card_eq (empty_subset (B \ C)) (by simp) hbc
  have hle := card_union_le W (univ.image f)
  obtain ⟨U,hwu,hu,huc⟩ := exists_subsuperset_card_eq
    (union_subset (hw.trans sdiff_subset) hs) (by omega : (W ∪ univ.image f).card ≤ d+2) hbl
  have hint : (U ∩ C).card ≤ d := by
    have hsub : W ⊆ U \ C :=
      subset_sdiff.mpr ⟨subset_union_left.trans hwu,(subset_sdiff.mp hw).2⟩
    have := card_le_card hsub
    have := card_sdiff_add_card_inter U C
    omega
  refine ⟨U,hu,huc,?_,hint⟩
  intro A ha hua
  by_contra hno
  have hca : A ≠ C := by
    rintro rfl
    rw [inter_eq_left.mpr hua] at hint
    omega
  have hsize := card_le_card hua
  let R : D := ⟨A,mem_erase.mpr ⟨hca,mem_erase.mpr ⟨hno,mem_filter.mpr ⟨ha,by omega⟩⟩⟩⟩
  exact hn R (hua (hwu (mem_union_right _ (mem_image_of_mem f (mem_univ R)))))

variable [Fintype α]

theorem Tight.clique (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+2)
    (hb : B ∈ larger d F) (hc : C ∈ larger d F) (hn : B ≠ C) :
    (B \ C).card = 1 := by
  have hpos := card_pos.mpr (sdiff_nonempty.mpr
    (fun h => hn (hac B (mem_filter.mp hb).1 C (mem_filter.mp hc).1 h)))
  by_contra hh
  obtain ⟨U,hu,huc,hp,hint⟩ := private_separated hac hb hc hk (by omega)
  have := ht.small_intersection hd hac hv hl (mem_filter.mp hb).1 hu huc hp hc hint
  omega

/-- The contradiction is for failure of the original conjunction, including
equality on a proper subset of the ground set. -/
theorem few_failure_clique (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+2)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    (larger d F).card = d+2 ∧
    ∀ B ∈ larger d F, ∀ C ∈ larger d F, B ≠ C → (B \ C).card = 1 := by
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl hbad
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hge : d+2 ≤ (larger d G).card := by
    by_contra! h
    obtain ⟨r,V,hdr,hvc,he⟩ :=
      (few_large_shadow hd ht.nonempty ha hv' hl' (by omega)).2.mp ht.equal
    exact hn ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  have hs : larger d G ⊆ larger d F := larger_mono hg
  have heq := eq_of_subset_of_card_le hs (hk.trans hge)
  rw [← heq] at hk ⊢
  exact ⟨le_antisymm hk hge,fun _ hb _ hc h => ht.clique hd ha hv' hl' hk hb hc h⟩

end VCShadow
#print axioms VCShadow.Tight.clique
#print axioms VCShadow.few_failure_clique
