import CubeThrough

/-!
# A missing unit in the projected Sauer bound

A double-section member cannot lie in a three-cube: all strict projections
below it must lift with both endpoints, and all above it with neither.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {x y : α} {R : Finset α} {d : ℕ}

theorem twin_no_cube (hac : IsAC F) (hr : R ∈ twins x y F) (hd : 3 ≤ d) :
    ¬ Through (cut x y F) R d := by
  rintro ⟨T,A,hc,⟨hdis,hcube⟩,P,hp,rfl⟩
  have hlt {U V : Finset α} (hu : U ⊆ V) (hv : V ⊆ T) (hne : U.card < V.card) :
      A ∪ U ⊂ A ∪ V := by
    refine ⟨union_subset_union Subset.rfl hu,fun h => ?_⟩
    have := card_le_card h
    rw [card_union_of_disjoint (disjoint_of_subset_right hv hdis),
      card_union_of_disjoint (disjoint_of_subset_right (hu.trans hv) hdis)] at this
    omega
  by_cases h : 2 ≤ P.card
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have ha := hcube ∅ (empty_subset _)
    have hai := hcube {i} (singleton_subset_iff.mpr (hp hi))
    have h1 := twin_below hac hr ha (hlt (empty_subset _) hp (by rw [card_empty];omega))
    have h2 := twin_below hac hr hai (hlt (singleton_subset_iff.mpr hi) hp (by rw [card_singleton];omega))
    have he := hac _ h1 _ h2
      (insert_subset_insert _ (insert_subset_insert _ (union_subset_union Subset.rfl (empty_subset _))))
    obtain ⟨hx,hy,_,_⟩ := twins_lift hac hr
    have hin : i ∉ A := fun h' => disjoint_left.mp hdis h' (hp hi)
    have hix : i ≠ x := fun e => hx (mem_union_right _ (e ▸ hi))
    have hiy : i ≠ y := fun e => hy (mem_union_right _ (e ▸ hi))
    have hm : i ∈ insert x (insert y (A ∪ ({i} : Finset α))) := by simp
    rw [← he] at hm
    simp [hin,hix,hiy] at hm
  · obtain ⟨W,hpw,hwt,hw⟩ := exists_subsuperset_card_eq hp
      (by omega : P.card ≤ 2) (by omega)
    have h1 := twin_above hac hr (hcube W hwt) (hlt hpw hwt (by omega))
    have h2 := twin_above hac hr (hcube T Subset.rfl) (hlt hp Subset.rfl (by omega))
    have hs := hlt hwt Subset.rfl (by omega)
    exact hs.2 (hac _ h1 _ h2 hs.1 ▸ Subset.rfl)

theorem no_projection_max [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hd : 3 ≤ d) (ht : (twins x y F).Nonempty)
    (h : (cut x y F).card = (cut x y F).shatterer.card)
    (ha : shadow d (cut x y F) ⊆ (cut x y F).shatterer) : False := by
  obtain ⟨R,hr⟩ := ht
  obtain ⟨hx,hy,hx',_,_⟩ := (twins_iff hac).mp hr
  have hc := hl _ hx'
  rw [card_insert_of_notMem hx] at hc
  have hm : R ∈ cut x y F := mem_project.mpr ⟨hy,Or.inl (mem_project.mpr ⟨hx,Or.inr hx'⟩)⟩
  exact twin_no_cube hac hr hd (extremal_through h (project_vc (project_vc hv x) y)
    ha hm (by omega))

/-- Every nonempty shattered trace must be in the projected shadow.
For dimension three this follows already from coverage at ranks 1 and 2. -/
def TracesPaid (d : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  ∀ S : Finset α, (cut x y F).Shatters S → S.Nonempty → S ∈ cut x y (shadow d F)

theorem projection_bound_paid [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hd : 3 ≤ d) (hp : TracesPaid d F x y)
    (ht : (twins x y F).Nonempty) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card := by
  classical
  let P := cut x y F
  let V := cut x y (shadow d F)
  have hsub : P.shatterer ⊆ insert ∅ V := by
    intro S hs
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (hp S (mem_shatterer.mp hs) hne)
  have h1 := card_le_card_shatterer P
  have h2 := card_le_card hsub
  have h3 := card_insert_le (∅ : Finset α) V
  change P.card ≤ V.card
  by_contra! hn
  have he : P.shatterer = insert ∅ V := eq_of_subset_of_card_le hsub (by omega)
  apply no_projection_max hac hv hl hd ht (show P.card = P.shatterer.card by omega)
  rw [show cut x y F = P from rfl,he]
  intro S hs
  obtain ⟨hsc,A,ha,hsa⟩ := mem_shadow.mp hs
  obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
  have hx : x ∉ S := fun h => notMem_erase x B (mem_erase.mp (hsa h)).2
  have hy : y ∉ S := fun h => notMem_erase y _ (hsa h)
  refine mem_insert_of_mem (in_cut.mpr ⟨S,mem_shadow.mpr
    ⟨hsc,B,hb,hsa.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,?_⟩)
  rw [erase_eq_self.mpr hx,erase_eq_self.mpr hy]

end VCShadow.Sections
#print axioms VCShadow.Sections.projection_bound_paid
