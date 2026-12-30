import SingleHole

/-!
# A support bound for every counterexample with a single missing neighbor

At x,y one missing third point suffices. Other pairs through x or y
may each have several missing points. The local maximum of the sum
of the two missing degrees is the only parameter of the support estimate.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x y z : α} {m : ℕ}

theorem all_pairs_miss (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hbad : (shadow 3 F).card ≤ F.card) (hn : ¬ Layer 3 F) :
    MissingOne F (usedPoints F) := by
  intro x hx y hy hxy
  by_contra! hh
  have ht (z : α) (hz : z ∈ usedPoints F) (hzx : z ≠ x) (hzy : z ≠ y) :
      ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A := by_contradiction (hh z hz hzx hzy)
  obtain ⟨A,ha⟩ := hne
  have hsize := (hl _ ha).trans (card_le_card (in_used ha))
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ usedPoints F ⊆ {x,y} from fun hs => by
    have := (card_le_card hs).trans card_le_two;omega)
  obtain ⟨hzq,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  obtain ⟨B,hb,hxb,hyb,_⟩ := ht z hzq hzn.1 hzn.2
  have hp : ThroughPair F x y := ⟨mem_nbr.mpr ⟨hxy.symm,B,hb,hxb,hyb⟩,ht⟩
  obtain ⟨hle,hiff⟩ := through_pair_shadow ⟨A,ha⟩ hac hv hl hp
  exact hn (hiff.mp (le_antisymm hle hbad))

theorem one_hole_size (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hbad : (shadow 3 F).card ≤ F.card) (hn : ¬ Layer 3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z})
    (hm : ∀ a ∈ rest x y F, (absentNbr (twins x y (shadow 3 F)) (rest x y F) a).card ≤ m) :
    (usedPoints F).card ≤ 2*(m*m)+5 := by
  let K := twins x y (shadow 3 F)
  let D := twins x y F
  let U := rest x y F
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have h3 := single_allowance hxy hu
  have hh := all_pairs_miss hne hac hv hl hbad hn
  have hz : z ∈ U := by
    obtain ⟨hz,hzx,hzy,_⟩ := in_missing.mp
      (show z ∈ missingLink F x y from hu.symm ▸ mem_singleton_self _)
    exact pair_rest_iff.mpr ⟨hz,hzx,hzy⟩
  have hc : U.card + 2 = (usedPoints F).card := by
    unfold U rest
    have h0 := card_erase_add_one hx
    have h4 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,hy⟩)
    omega
  rcases D.eq_empty_or_nonempty with he | hD
  · have hs := cut_allowance (by decide) hac hv hl x y
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
    rw [he,card_empty] at h1
    have hu' : U.card ≤ m+1+K.card := (incident_cost (hm z hz)).trans
      (Nat.add_le_add_left (card_filter_le _ _) _)
    have : m ≤ m*m := Nat.le_mul_self _
    omega
  have hs := strict_allowance (by decide) hac hv hl hD
  have hgap : K.card ≤ D.card+1 := by unfold K D;omega
  have ht := near_container (twins_ac hac x y) (double_vc (project_vc hv x) y)
    (twins_rank (k := 2) hac hl x y) (shadow_twins hac x y)
    (fun T ht => exchange_inside T ht) hz hgap hm
    (fun a ha haz => exchange_nonempty hh hxy hx hu ha haz)
  change U.card ≤ 2*(m*m)+3 at ht
  omega

theorem one_hole_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : (missingLink F x y).card ≤ 1)
    (hm : ∀ a ∈ rest x y F, (missingLink F x a).card + (missingLink F y a).card ≤ m)
    (hq : 2*(m*m)+5 < (usedPoints F).card) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hlt : F.card < (shadow 3 F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hbad := le_of_not_gt hlt
  have hL : Layer 3 F := by
    by_contra hn
    obtain ⟨z,hz,hzx,hzy,hh⟩ := all_pairs_miss hne hac hv hl hbad hn x hx y hy hxy
    have hmem := in_missing.mpr ⟨hz,hzx,hzy,hh⟩
    have he := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem)
      (by rw [card_singleton]; exact hu)).symm
    apply hq.not_ge
    refine one_hole_size hne hac hv hl hbad hn hx hy hxy he ?_
    exact fun a ha => (card_le_card (exchange_misses hxy ha)).trans
      ((card_union_le _ _).trans (hm a ha))
  exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_size
#print axioms VCShadow.Sections.one_hole_shadow
