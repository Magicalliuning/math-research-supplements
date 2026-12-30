import CriticalTails

/-!
# Rooting an excess at an arbitrary matched pair

Fix any tail to leave out. Every shadow face gets its own remaining
tail and thus its own negative target. The two lifts are actual
members, and the negative target contains strictly more than the tail.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G R : Finset (Finset α)}
    {k : ℕ} {U T : Finset α} {x : α} {f : Finset α → Finset α}

theorem Critical.face_margin (h : Critical k R) (hg : G ⊆ shadow k R) (hn : G.Nonempty) :
    G.card < (G.biUnion (fun S => R.filter (S ⊆ ·))).card := by
  let D := G.biUnion (fun S => R.filter (S ⊆ ·))
  have hs : D ⊆ R := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hd : D.Nonempty := by
    obtain ⟨S,hS⟩ := hn
    obtain ⟨_,A,ha,hsa⟩ := mem_shadow.mp (hg hS)
    exact ⟨A,mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨ha,hsa⟩⟩⟩
  refine lt_of_le_of_lt (card_le_card ?_) (h.remove hs hd)
  intro S hS
  refine mem_sdiff.mpr ⟨hg hS,?_⟩
  intro h'
  obtain ⟨_,A,ha,hsa⟩ := mem_shadow.mp h'
  obtain ⟨ha',hno⟩ := mem_sdiff.mp ha
  exact hno (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨ha',hsa⟩⟩)

theorem Critical.assign (h : Critical k R) (U : Finset α) :
    ∃ g : shadow k R → Finset α, Function.Injective g ∧
      ∀ T, g T ∈ R ∧ g T ≠ U ∧ T.val ⊆ g T := by
  let a := fun T : shadow k R => (R.filter (T.val ⊆ ·)).erase U
  have hall (L : Finset (shadow k R)) : L.card ≤ (L.biUnion a).card := by
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp
    have hs : L.image Subtype.val ⊆ shadow k R := by
      intro T ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact i.property
    have hh := h.face_margin hs (hn.image _)
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    have hle : (L.image Subtype.val).biUnion (fun S => R.filter (S ⊆ ·)) ⊆
        insert U (L.biUnion a) := by
      intro B hb
      obtain ⟨S,hs',hbs⟩ := mem_biUnion.mp hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs'
      by_cases he : B = U
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨he,hbs⟩⟩)
    have := (card_le_card hle).trans (card_insert_le _ _)
    omega
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp hall
  refine ⟨g,hg,?_⟩
  intro T
  obtain ⟨he,hh⟩ := mem_erase.mp (hg' T)
  exact ⟨(mem_filter.mp hh).1,he,(mem_filter.mp hh).2⟩

theorem Paired.lift (h : Paired k F x R f) (ha : IsAC F) (hu : U ∈ R) :
    insert x U ∈ F ∧ x ∉ U ∧ f U ∈ F ∧ x ∉ f U ∧ U ⊂ f U := by
  obtain ⟨hU,hx⟩ := mem_memberSubfamily.mp (h.tails hu)
  obtain ⟨hb,hn,hs⟩ := mem_extensions.mp (h.target _ hu)
  exact ⟨hU,hx,hb,hn,hs,fun hh => no_reverse ha (h.tails hu)
    (mem_nonMemberSubfamily.mpr ⟨hb,hn⟩) hh⟩

theorem Paired.root (h : Paired k F x R f) (ha : IsAC F) (hu : U ∈ R) :
    ∃ g : shadow k R → Finset α, Function.Injective g ∧ Function.Injective (f ∘ g) ∧
      ∀ T, g T ∈ R ∧ f (g T) ≠ f U ∧ T.val ⊆ g T ∧ g T ⊂ f (g T) := by
  obtain ⟨g,hg,hg'⟩ := h.toCritical.assign U
  refine ⟨g,hg,?_,?_⟩
  · intro S T he
    exact hg (h.distinct (hg' S).1 (hg' T).1 he)
  intro T
  obtain ⟨hm,hn,hs⟩ := hg' T
  exact ⟨hm,fun he => hn (h.distinct hm hu he),hs,(h.lift ha hm).2.2.2.2⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Critical.face_margin
#print axioms VCShadow.Descent.Paired.root
