import BlockCount

/-!
# Strictness at a genuine cut

Every higher shattered test costs a strict unit in its fiber. If
there are none, one can drop an inside point to exhibit an unused
outside test in the actual shadow.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {E T U V A : Finset α} {d : ℕ}

def Balanced (d : ℕ) (F : Finset (Finset α)) (E : Finset α) : Prop :=
  ∀ U ∈ traces E F, (fiber F E U).card ≤ (charges (d-U.card) (fiber F E U)).card ∧
    ((high (d-U.card) (fiber F E U)).Nonempty →
      (fiber F E U).card < (charges (d-U.card) (fiber F E U)).card)

def Affordable (d : ℕ) (F : Finset (Finset α)) (E : Finset α) : Prop :=
  ∀ T, (upperPosts d F E T).card ≤ (shadow (d-T.card) (upperPosts d F E T)).card

theorem unused_slot (hp : IsAC (traces E F)) (hn : T.Nonempty)
    (hem : ∀ B ∈ traces E F, ¬ (high (d-B.card) (fiber F E B)).Nonempty)
    (hu : U ∈ traces E F) (hvu : V ⊂ U) (hvt : V ∪ T ∈ slot d F E T) :
    (posted d F E T).card < (slot d F E T).card := by
  let P := posted d F E T
  let f := fun Y : Finset α => Y ∪ T
  have hmem (Y : Finset α) (hy : Y ∈ P) :
      f Y ∈ slot d F E T ∧ E ∩ f Y = Y := by
    obtain ⟨hY,hT⟩ := post_iff.mp hy
    obtain ⟨hye,hdis,_,B,hb,hb'⟩ := from_post hy
    have ht : T ∈ shadow (d-Y.card) (fiber F E Y) :=
      (mem_union.mp hT).resolve_right (fun hh => hem _ hY ⟨T,hh⟩)
    have hpos := card_pos.mpr hn
    have hc := (mem_shadow.mp ht).1
    refine ⟨mem_filter.mpr ⟨mem_shadow.mpr ⟨?_,B,hb,hb'⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (disjoint_of_subset_left hye hdis)]
      omega
    · ext i
      have h1 : i ∈ Y → i ∈ E := fun hi => hye hi
      have h2 : i ∈ E → i ∉ T := fun hi => disjoint_left.mp hdis hi
      simp only [f,mem_sdiff,mem_union]
      tauto
    unfold f
    rw [inter_union_distrib_left,inter_eq_right.mpr hye,
      disjoint_iff_inter_eq_empty.mp hdis,union_empty]
  have hinj : Set.InjOn f P := by
    intro Y hY B hB he
    exact (hmem Y hY).2.symm.trans ((congrArg (E ∩ ·) he).trans (hmem B hB).2)
  have hsub : P.image f ⊂ slot d F E T := by
    refine ⟨?_,?_⟩
    · intro X hx
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      exact (hmem Y hy).1
    intro hs
    obtain ⟨Y,hy,hy'⟩ := mem_image.mp (hs hvt)
    have hye := (hmem Y hy).2
    rw [hy'] at hye
    obtain ⟨_,hd,_⟩ := from_post hy
    have hvE : V ⊆ E := by
      obtain ⟨B,_,he⟩ := mem_image.mp hu
      exact hvu.1.trans (he.symm.subset.trans inter_subset_left)
    rw [inter_union_distrib_left,inter_eq_right.mpr hvE,
      disjoint_iff_inter_eq_empty.mp hd,union_empty] at hye
    have he := hp Y (post_iff.mp hy).1 _ hu (hye.symm.subset.trans hvu.1)
    exact hvu.2 (hye.trans he).symm.subset
  have := card_lt_card hsub
  rwa [card_image_of_injOn hinj] at this

theorem spare_slot (hd : 1 ≤ d) (hl : Large d F) (hp : IsAC (traces E F)) (ha : A ∈ F)
    (hpos : (E ∩ A).Nonempty) (hout : (A \ E).Nonempty)
    (hem : ∀ B ∈ traces E F, ¬ (high (d-B.card) (fiber F E B)).Nonempty) :
    ∃ T, (posted d F E T).card < (slot d F E T).card := by
  let U := E ∩ A
  have hh : (A \ E).card + U.card = A.card := by
    unfold U
    rw [inter_comm]
    exact card_sdiff_add_card_inter A E
  have hm := hl _ ha
  have hu : 0 < U.card := card_pos.mpr hpos
  have := card_pos.mpr hout
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq
    (show d-U.card+1 ≤ (A \ E).card by omega)
  obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq (show d-T.card ≤ U.card by omega)
  have hvt : Disjoint E T := disjoint_of_subset_right ht disjoint_sdiff
  have hvE := hv.trans (inter_subset_left : U ⊆ E)
  have hdis := disjoint_of_subset_left hvE hvt
  have hvu : V ⊂ U := ssubset_of_subset_of_ne hv
    (fun he => by have := congrArg card he;omega)
  refine ⟨T,unused_slot (T := T) (U := U) hp (card_pos.mp (by omega)) hem
    (mem_image_of_mem _ ha) hvu ?_⟩
  refine mem_filter.mpr ⟨mem_shadow.mpr ⟨by rw [card_union_of_disjoint hdis];omega,A,ha,
    union_subset (hv.trans inter_subset_right) (ht.trans sdiff_subset)⟩,?_⟩
  ext i
  have h1 : i ∈ V → i ∈ E := fun hi => hvE hi
  have h2 : i ∈ E → i ∉ T := fun hi => disjoint_left.mp hvt hi
  simp only [mem_sdiff,mem_union]
  tauto

theorem strict_cut [Fintype α] (hd : 1 ≤ d) (hl : Large d F) (hv : F.vcDim ≤ d)
    (hp : IsAC (traces E F)) (ha : A ∈ F) (hpos : (E ∩ A).Nonempty)
    (hout : (A \ E).Nonempty) (hb : Balanced d F E) (hs : Affordable d F E) :
    F.card < (shadow d F).card := by
  rw [fiber_count F E,slot_count d F E]
  have h1 := fun U hU => (hb U hU).1
  have h2 := fun T (_ : T ∈ (univ : Finset (Finset α))) => post_bound hp hv (hs T)
  by_cases hn : ∃ U ∈ traces E F, (high (d-U.card) (fiber F E U)).Nonempty
  · obtain ⟨U,hU,hh⟩ := hn
    have hlt := sum_lt_sum h1 ⟨U,hU,(hb U hU).2 hh⟩
    rw [swap_count] at hlt
    exact hlt.trans_le (sum_le_sum h2)
  obtain ⟨T,ht⟩ := spare_slot hd hl hp ha hpos hout (fun B hb hh => hn ⟨B,hb,hh⟩)
  have hle := sum_le_sum h1
  rw [swap_count] at hle
  exact hle.trans_lt (sum_lt_sum h2 ⟨T,mem_univ _,ht⟩)

end VCShadow.High
#print axioms VCShadow.High.strict_cut
