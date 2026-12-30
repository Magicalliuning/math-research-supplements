import HighPairs
import TraceTransfer

/-!
# Decomposing an antichain by its traces on a fixed set

For a trace U on E, the fiber consists of the parts outside E.
Charge its shadow of order d-|U| and the higher shattered sets.
All charges stay disjoint from E.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {E U V X T A : Finset α} {r d : ℕ}

def fiber (F : Finset (Finset α)) (E U : Finset α) :=
  (F.filter fun A => E ∩ A = U).image fun A => A \ E

theorem mem_fiber : X ∈ fiber F E U ↔ ∃ A ∈ F, E ∩ A = U ∧ A \ E = X := by
  simp only [fiber,mem_image,mem_filter]
  grind

theorem fiber_ne (hu : U ∈ traces E F) : (fiber F E U).Nonempty := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  exact ⟨_,mem_fiber.mpr ⟨A,ha,rfl,rfl⟩⟩

theorem fiber_inside (hx : X ∈ fiber F E U) :
    U ⊆ E ∧ Disjoint E X ∧ U ∪ X ∈ F := by
  obtain ⟨A,ha,rfl,rfl⟩ := mem_fiber.mp hx
  have he : E ∩ A ∪ (A \ E) = A := by ext; simp only [mem_union,mem_inter,mem_sdiff];tauto
  exact ⟨inter_subset_left,disjoint_sdiff,he.symm ▸ ha⟩

theorem fiber_ac (hac : IsAC F) (E U : Finset α) : IsAC (fiber F E U) := by
  intro X hx Y hy hs
  obtain ⟨hu,_,hX⟩ := fiber_inside hx
  obtain ⟨_,hd',hY⟩ := fiber_inside hy
  have he := hac _ hX _ hY (union_subset_union Subset.rfl hs)
  refine Subset.antisymm hs ?_
  intro i hi
  exact (mem_union.mp (he.symm.subset (mem_union_right _ hi))).resolve_left
    (fun h => disjoint_left.mp hd' (hu h) hi)

theorem fiber_large (hl : Large d F) (hu : U.card ≤ d) : Large (d-U.card) (fiber F E U) := by
  intro X hx
  obtain ⟨_,_,ha⟩ := fiber_inside hx
  have := (hl _ ha).trans (card_union_le _ _)
  omega

theorem fiber_count (F : Finset (Finset α)) (E : Finset α) :
    F.card = ∑ U ∈ traces E F, (fiber F E U).card := by
  have hc : F.card = ∑ U ∈ traces E F, (F.filter fun A => E ∩ A = U).card :=
    card_eq_sum_card_fiberwise (f := fun A => E ∩ A) fun _ ha => mem_image_of_mem _ ha
  rw [hc]
  refine sum_congr rfl ?_
  intro U _
  refine (card_image_of_injOn ?_).symm
  intro A ha B hb he
  have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  change A \ E = B \ E at he
  ext i
  have h1 := Finset.ext_iff.mp he i
  have h2 := Finset.ext_iff.mp hh i
  simp only [mem_sdiff,mem_inter] at h1 h2
  tauto

def charges (r : ℕ) (G : Finset (Finset α)) := shadow r G ∪ high r G

theorem charged (ht : T ∈ charges r F) : r ≤ T.card ∧ ∃ X ∈ F, T ⊆ X := by
  rcases mem_union.mp ht with h | h
  · exact ⟨(mem_shadow.mp h).1.ge,(mem_shadow.mp h).2⟩
  exact ⟨(mem_high.mp h).2.le,(mem_high.mp h).1.exists_superset⟩

theorem charged_outside (ht : T ∈ charges r (fiber F E U)) : Disjoint E T := by
  obtain ⟨_,X,hx,htx⟩ := charged ht
  exact disjoint_of_subset_right htx (fiber_inside hx).2.1

theorem charges_card (r : ℕ) (F : Finset (Finset α)) :
    (charges r F).card = (shadow r F).card + (high r F).card := by
  refine card_union_of_disjoint (disjoint_left.mpr ?_)
  intro T ht hh
  exact (mem_high.mp hh).2.ne (mem_shadow.mp ht).1.symm

theorem charge_zero (hac : IsAC F) :
    F.card ≤ (charges 0 F).card ∧ ((high 0 F).Nonempty → F.card < (charges 0 F).card) := by
  rw [charges_card]
  by_cases he : ∅ ∈ F
  · have hf : F ⊆ shadow 0 F := by
      intro A ha
      have hh := hac _ he _ ha (empty_subset _)
      exact mem_shadow.mpr ⟨by rw [← hh,card_empty],A,ha,Subset.rfl⟩
    have := card_le_card hf
    refine ⟨by omega,fun h => ?_⟩
    have := card_pos.mpr h
    omega
  have hl : Large 0 F := fun A ha => card_pos.mpr
    (nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem ha he))
  exact ⟨corrected (by decide) hac hl,strict_high (by decide) hac hl⟩

theorem fiber_bound (hac : IsAC F) (hl : Large d F)
    (hr : d ≤ U.card+2) :
    (fiber F E U).card ≤ (charges (d-U.card) (fiber F E U)).card ∧
      ((high (d-U.card) (fiber F E U)).Nonempty →
       (fiber F E U).card < (charges (d-U.card) (fiber F E U)).card) := by
  have ha := fiber_ac hac E U
  rcases le_total d U.card with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    exact charge_zero ha
  rw [charges_card]
  exact ⟨corrected (by omega) ha (fiber_large hl h),strict_high (by omega) ha (fiber_large hl h)⟩

end VCShadow.High
#print axioms VCShadow.High.fiber_count
#print axioms VCShadow.High.fiber_bound
