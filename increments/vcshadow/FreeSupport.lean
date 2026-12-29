import PrivateFace

/-!
# Sparse larger members on unrestricted support

The threshold below requires neither transversals nor positive weights.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {U B Q : Finset α} {d : ℕ}

def bottom (d : ℕ) (F : Finset (Finset α)) := F.filter fun A => A.card = d+1

theorem split_count (hl : Large d F) :
    (bottom d F).card + (larger d F).card = F.card := by
  have hdis : Disjoint (bottom d F) (larger d F) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2.ne (mem_filter.mp h1).2.symm
  have he : bottom d F ∪ larger d F = F := by
    ext A
    constructor
    · exact fun h => (mem_union.mp h).elim (fun h' => (mem_filter.mp h').1)
        fun h' => (mem_filter.mp h').1
    · intro ha
      rcases (hl A ha).eq_or_lt with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,he.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
  rw [← card_union_of_disjoint hdis,he]

theorem exists_private (hac : IsAC F) (hb : B ∈ larger d F)
    (hk : (larger d F).card ≤ d+3) :
    ∃ U ⊆ B, U.card = d+2 ∧ ∀ A ∈ F, U ⊆ A → A = B := by
  classical
  obtain ⟨hbf,hbc⟩ := mem_filter.mp hb
  let D := (larger d F).erase B
  have hchoice (C : D) : ∃ x ∈ B, x ∉ C.val := by
    obtain ⟨hne,hc⟩ := mem_erase.mp C.property
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr
      (fun h => hne (hac B hbf _ (mem_filter.mp hc).1 h).symm)
    exact ⟨i,mem_sdiff.mp hi⟩
  choose f hf hn using hchoice
  have hs : univ.image f ⊆ B := by
    intro i hi
    obtain ⟨C,_,rfl⟩ := mem_image.mp hi
    exact hf C
  have hc : (univ.image f).card ≤ d+2 := card_image_le.trans (by
    rw [card_univ,Fintype.card_coe]
    unfold D
    have := card_erase_add_one hb
    omega)
  obtain ⟨U,hfu,hu,huc⟩ := exists_subsuperset_card_eq hs hc hbc
  refine ⟨U,hu,huc,?_⟩
  intro A ha hua
  by_contra hne
  have hle := card_le_card hua
  let C : D := ⟨A,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨ha,by omega⟩⟩⟩
  exact hn C (hua (hfu (mem_image_of_mem f (mem_univ C))))

theorem Tight.free_face (ht : Tight d F) (hd : 1 ≤ d) (hl : Large d F)
    (hb : B ∈ F) (hu : U ⊆ B) (hp : ∀ A ∈ F, U ⊆ A → A = B) :
    ∀ P ⊆ U, P.card = d → ∃ A ∈ F, P ⊆ A ∧ ¬ U ⊆ A := by
  intro P hP hc
  have he : P ∈ shadow d (F.erase B) := by
    rw [ht.erase_shadow hd hl hb]
    exact mem_shadow.mpr ⟨hc,B,hb,hP.trans hu⟩
  obtain ⟨_,A,ha,hpa⟩ := mem_shadow.mp he
  obtain ⟨hn,haf⟩ := mem_erase.mp ha
  exact ⟨A,haf,hpa,fun h => hn (hp A haf h)⟩

omit [DecidableEq α] in
theorem facets_size (hu : U.card = d+2) :
    (U.powersetCard (d+1)).card = d+2 := by
  have h := Nat.choose_symm (show 1 ≤ d+2 by omega)
  rw [show d+2-1 = d+1 by omega, Nat.choose_one_right] at h
  rw [card_powersetCard,hu,h]

variable [Fintype α]

theorem bottom_independent (hac : IsAC F) (hv : F.vcDim ≤ d) :
    Function.Injective (incidence d (bottom d F)) := by
  have hs : bottom d F ⊆ F := filter_subset _ _
  apply internal_injective (hac.subfamily hs) (fun _ ha => (mem_filter.mp ha).2.ge)
  exact internal_of_uniform (r := d+1) (subfamily_vc hv hs) (fun _ ha => (mem_filter.mp ha).2)

theorem Tight.facets_bound (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hb : B ∈ F)
    (hu : U ⊆ B) (hc : U.card = d+2) (hp : ∀ A ∈ F, U ⊆ A → A = B) :
    d+2 ≤ (larger d F).card := by
  let H := bottom d F
  have hs : H ⊆ F := filter_subset _ _
  have hi := adjoin_facets hv hc hu hb (ht.free_face hd hl hb hu hp)
    (H := H) (fun _ h => (mem_filter.mp h).2) (fun R hR => ⟨R,hs hR,rfl⟩)
    (bottom_independent hac hv)
  have hdis : Disjoint H (U.powersetCard (d+1)) := by
    refine disjoint_left.mpr ?_
    intro R hr hr'
    have he := hac R (hs hr) B hb ((mem_powersetCard.mp hr').1.trans hu)
    have hrC := (mem_powersetCard.mp hr').2
    have := card_le_card hu
    rw [he] at hrC
    omega
  have hsub : shadow d (H ∪ U.powersetCard (d+1)) ⊆ shadow d F := by
    intro T hT
    obtain ⟨htc,R,hr,htr⟩ := mem_shadow.mp hT
    rcases mem_union.mp hr with h | h
    · exact mem_shadow.mpr ⟨htc,R,hs h,htr⟩
    · exact mem_shadow.mpr ⟨htc,B,hb,htr.trans ((mem_powersetCard.mp h).1.trans hu)⟩
  have hle := (card_le_shadow_of_injective hi).trans (card_le_card hsub)
  rw [card_union_of_disjoint hdis,facets_size hc,← ht.equal,← split_count hl] at hle
  exact Nat.le_of_add_le_add_left hle

theorem few_large_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+1) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hs : F.card < (shadow d F).card
  · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hs)
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hk' := (card_le_card (larger_mono hg)).trans hk
  have hr : ∀ A ∈ G, A.card = d+1 := by
    intro A hA
    by_contra hn
    have := hl' A hA
    have hb : A ∈ larger d G := mem_filter.mpr ⟨hA,by omega⟩
    obtain ⟨U,hu,hc,hp⟩ := exists_private ha hb (by omega)
    have := ht.facets_bound hd ha hv' hl' hA hu hc hp
    omega
  obtain ⟨r,V,hdr,hvc,he⟩ := (uniform_shadow hd ht.nonempty ha hv' hl' hr).2.mp ht.equal
  have lay : Layer d F := ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.Tight.facets_bound
#print axioms VCShadow.few_large_shadow
