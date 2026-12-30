import WidthCut
import Mathlib.Combinatorics.Hall.Finite

/-!
# A finite deficiency form of Hall's theorem

Add exactly |L|-b-1 dummy targets. At least b+1 source vertices
are then sent to genuine targets.
-/
namespace VCShadow.Descent
open Finset

theorem partial_matching {β γ : Type*} [DecidableEq γ] [Inhabited γ]
    (L : Finset β) (edges : β → Finset γ) (b : ℕ)
    (h : ∀ S ⊆ L, S.card+b < L.card + (S.biUnion edges).card) :
    ∃ S ⊆ L, b < S.card ∧ ∃ f : β → γ, Set.InjOn f S ∧ ∀ a ∈ S, f a ∈ edges a := by
  classical
  let m := L.card-b-1
  have hb : b < L.card := by simpa using h ∅ (empty_subset _)
  let extra : Finset (γ ⊕ Fin m) := (univ : Finset (Fin m)).image Sum.inr
  have he : extra.card = m := by
    unfold extra
    rw [card_image_of_injective _ Sum.inr_injective,
      card_univ,Fintype.card_fin]
  let augmented := fun a : L => (edges a.val).image (Sum.inl : γ → γ ⊕ Fin m) ∪ extra
  have hh (T : Finset L) : T.card ≤ (T.biUnion augmented).card := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨t,ht⟩
    · simp
    let U := T.image Subtype.val
    have hu : U ⊆ L := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact i.property
    have hU : U.card = T.card := card_image_of_injective _ Subtype.val_injective
    let R := (U.biUnion edges).image (Sum.inl : γ → γ ⊕ Fin m)
    have hr : R.card = (U.biUnion edges).card := card_image_of_injective _ Sum.inl_injective
    have hd : Disjoint R extra := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,heq⟩ := mem_image.mp hj
      cases heq
    have hs : R ∪ extra ⊆ T.biUnion augmented := by
      intro i hi
      rcases mem_union.mp hi with h1 | h1
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h1
        obtain ⟨a,ha,hza⟩ := mem_biUnion.mp hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_image_of_mem _ hza)⟩
      exact mem_biUnion.mpr ⟨t,ht,mem_union_right _ h1⟩
    have hle := card_le_card hs
    rw [card_union_of_disjoint hd,hr,he] at hle
    have := h U hu
    unfold m at hle
    omega
  obtain ⟨g,hinj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' augmented).mp hh
  let S := (univ : Finset L).filter fun a => g a ∉ extra
  have hr : (univ : Finset L) \ S ⊆ (univ : Finset L).filter fun a => g a ∈ extra := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,by_contradiction fun hh' =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,hh'⟩)⟩
  have hs : ((univ : Finset L) \ S).card ≤ m := by
    rw [← he]
    exact card_le_card_of_injOn g (fun _ ha => (mem_filter.mp (hr ha)).2) hinj.injOn
  have hc := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,Fintype.card_coe] at hc
  let f := fun a : β => if ha : a ∈ L then (g ⟨a,ha⟩).elim id (fun _ => default) else default
  have hreal (a : L) (ha : a ∈ S) : g a = Sum.inl (f a.val) ∧ f a.val ∈ edges a.val := by
    have hi := (mem_union.mp (hg a)).resolve_right (mem_filter.mp ha).2
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hi
    have heq : f a.val = z := by
      simp only [f,dif_pos a.property,Subtype.coe_eta,← hz']
      rfl
    exact ⟨by rw [heq];exact hz'.symm,heq.symm ▸ hz⟩
  refine ⟨S.image Subtype.val,?_,?_,f,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact i.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    unfold m at hs
    omega
  · intro a ha b hb' hh'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
    exact congrArg Subtype.val (hinj ((hreal i hi).1.trans
      ((congrArg Sum.inl hh').trans (hreal j hj).1.symm)))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (hreal i hi).2

end VCShadow.Descent
#print axioms VCShadow.Descent.partial_matching
