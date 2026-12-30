import LastDistance
import AllGapOne
import ProjectedLink

/-!
# Strictly comparable projections at cross-rank distance two

A strict comparison must lose a point outside the retained coordinates.
If it can lose only one, a chain of two strict comparisons is impossible.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q A B X Y T : Finset α} {z : α}

def budgetPoints (G : Finset (Finset α)) :=
  (usedPoints G).filter fun i => ({i} : Finset α) ∈ G

theorem budget_mem : z ∈ budgetPoints G ↔ ({z} : Finset α) ∈ G :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨in_used h (mem_singleton_self _),h⟩⟩

theorem budget_card (hs : shadow 2 P ⊆ G) :
    (budgetPoints G).card + (shadow 2 P).card ≤ G.card := by
  let U := (budgetPoints G).image fun i => ({i} : Finset α)
  have hu : U ⊆ G := by
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact budget_mem.mp hi
  have hd : Disjoint U (shadow 2 P) := by
    refine disjoint_left.mpr ?_
    intro T ht hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hc := (mem_shadow.mp hh).1
    simp at hc
  have hh := card_le_card (union_subset hu hs)
  rw [card_union_of_disjoint hd] at hh
  unfold U at hh
  rwa [card_image_of_injective _ (by intro i j h;exact singleton_injective h)] at hh

theorem dropped_card (ha : Q ∩ A = X) :
    (A \ Q).card + X.card = A.card := by
  rw [← ha,inter_comm]
  exact card_sdiff_add_card_inter A Q

theorem trace_extends (h : X ∈ traces Q F) :
    X ⊆ Q ∧ ∃ A ∈ F, Q ∩ A = X ∧ X ⊆ A := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  exact ⟨inter_subset_left,A,ha,rfl,inter_subset_right⟩

theorem strict_outside (hac : IsAC F) (ha : A ∈ F) (he : Q ∩ A = X)
    (hy : Y ∈ traces Q F) (hxy : X ⊂ Y) : 1 ≤ (A \ Q).card := by
  obtain ⟨_,B,hb,hB,hyb⟩ := trace_extends hy
  apply card_pos.mpr
  apply sdiff_nonempty.mpr
  intro haQ
  have hA : A = X := (inter_eq_right.mpr haQ).symm.trans he
  have hab := hac A ha B hb (hA.subset.trans (hxy.1.trans hyb))
  exact hxy.2 (hB.symm.subset.trans (by rw [← hab,he]))

theorem short_comparison (hr : CrossDistance 2 F) (ha : A ∈ F)
    (he : Q ∩ A = X) (hy : Y ∈ traces Q F) (hxy : X ⊆ Y)
    (hs : (A \ Q).card ≤ 1) :
    ∃ B ∈ F, Q ∩ B = Y ∧ B.card ≤ A.card := by
  obtain ⟨_,B,hb,hB,hyb⟩ := trace_extends hy
  refine ⟨B,hb,hB,?_⟩
  by_contra! hlt
  have hsub : A \ B ⊆ A \ Q := by
    intro i hi
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hia,fun hiq => hib (hyb (hxy (he.subset (mem_inter.mpr ⟨hiq,hia⟩))))⟩
  have := (hr A ha B hb hlt).trans ((card_le_card hsub).trans hs)
  omega

theorem twice_outside (hac : IsAC F) (hr : CrossDistance 2 F)
    (ha : A ∈ F) (he : Q ∩ A = X) (hy : Y ∈ traces Q F) (hxy : X ⊂ Y)
    (ht : T ∈ traces Q F) (hyt : Y ⊂ T) : 2 ≤ (A \ Q).card := by
  by_contra! hlt
  obtain ⟨B,hb,hB,hc⟩ := short_comparison hr ha he hy hxy.1 (by omega)
  have := strict_outside hac hb hB ht hyt
  have := dropped_card he
  have := dropped_card hB
  have := card_lt_card hxy
  omega

theorem lift_triple (hs : X ∈ shadow 3 (traces Q F)) :
    X ∈ traces Q (shadow 3 F) := by
  obtain ⟨hc,Y,hy,hxy⟩ := mem_shadow.mp hs
  obtain ⟨hyq,A,ha,_,hya⟩ := trace_extends hy
  exact mem_image.mpr ⟨X,mem_shadow.mpr ⟨hc,A,ha,hxy.trans hya⟩,
    inter_eq_right.mpr (hxy.trans hyq)⟩

theorem absent_single (hn : ({z} : Finset α) ∉ traces Q (shadow 3 F))
    (ha : A ∈ F) (he : Q ∩ A = X) (hz : z ∈ X) :
    (A \ Q).card ≤ 1 := by
  by_contra! hlt
  exact hn (complete_trace ((singleton_subset_iff.mpr hz).trans he.symm.subset)
    (by rw [card_singleton];decide) (by rw [card_singleton];omega) ha)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.twice_outside
