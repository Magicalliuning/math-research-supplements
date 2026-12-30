import BlockScope

/-!
# A necessary crossing at every small deletion

Delete a nonempty proper set D of at most seven used points. If the
remaining traces are still an antichain then every small-trace fiber
has VC dimension at most its target order by counting complements.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {D E U : Finset α} {d : ℕ}

theorem split_seven (hl : Large d F) (hne : E.Nonempty) (he : E ⊂ usedPoints F)
    (hp : IsAC (traces E F)) (hs : (usedPoints F \ E).card ≤ 7) : Split d F E := by
  refine ⟨hne,he,hp,?_⟩
  intro V _ hlt
  have hsub : usedPoints (fiber F E V) ⊆ usedPoints F \ E := by
    intro i hi
    obtain ⟨A,ha,hia⟩ := mem_used.mp hi
    obtain ⟨_,hd,hA⟩ := fiber_inside ha
    exact mem_sdiff.mpr ⟨in_used hA (mem_union_right _ hia),
      fun h' => disjoint_left.mp hd h' hia⟩
  have := (card_le_card hsub).trans hs
  apply Lubell.complement_vc
  intro B hb
  have := fiber_large hl (by omega : V.card ≤ d) B hb
  omega

theorem projection_closed (F : Finset (Finset α)) (D : Finset α) :
    IsAC (traces (usedPoints F \ D) F) ↔
      ∀ A ∈ F, ∀ B ∈ F, A \ B ⊆ D → B \ A ⊆ D := by
  let E := usedPoints F \ D
  have hh {A B : Finset α} (ha : A ∈ F) :
      E ∩ A ⊆ E ∩ B ↔ A \ B ⊆ D := by
    constructor
    · intro h i hi
      obtain ⟨hia,hin⟩ := mem_sdiff.mp hi
      by_contra hno
      exact hin (mem_inter.mp (h (mem_inter.mpr ⟨mem_sdiff.mpr ⟨in_used ha hia,hno⟩,hia⟩))).2
    intro h i hi
    obtain ⟨hie,hia⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hie,by_contradiction fun hn =>
      (mem_sdiff.mp hie).2 (h (mem_sdiff.mpr ⟨hia,hn⟩))⟩
  constructor
  · intro hp A ha B hb hD
    have he := hp _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) ((hh ha).mpr hD)
    exact (hh hb).mp he.symm.subset
  intro h A ha B hb hab
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  exact Subset.antisymm hab ((hh hy).mpr (h _ hx _ hy ((hh hx).mp hab)))

theorem Core.crossing (h : Core d F) (hn : D.Nonempty) (hs : D ⊂ usedPoints F)
    (hc : d = 3 ∨ D.card ≤ 7) :
    ∃ A ∈ F, ∃ B ∈ F, A \ B ⊆ D ∧ ¬ B \ A ⊆ D := by
  by_contra! hh
  have hp := (projection_closed F D).mpr hh
  have he : usedPoints F \ D ⊂ usedPoints F := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hs.1 hi))).2 hi⟩
  have hne := sdiff_nonempty.mpr hs.2
  apply h.unsplit (usedPoints F \ D)
  rcases hc with rfl | hc
  · exact split_three hne he hp
  exact split_seven h.large hne he hp (by rw [Finset.sdiff_sdiff_eq_self hs.1];exact hc)

end VCShadow.High
#print axioms VCShadow.High.Core.crossing
