import TripleCost

/-!
# Dimension three when the missing triples form a partial Steiner triple system

No absolute bound on the support is imposed. Strictness holds if every
pair belongs to exactly one missing triple and at least eight points are used.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

theorem linear_missing_shadow (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (hl : Large 3 F) (hu : MissingAtMostOne F (usedPoints F)) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  let Q := usedPoints F
  by_cases hq : 8 ≤ Q.card
  · by_cases h : MissingOne F Q
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q.erase x).card by
        rw [card_erase_of_mem hx];omega)
      obtain ⟨hyx,hyq⟩ := mem_erase.mp hy
      obtain ⟨z,hz,hzx,hzy,hole⟩ := h _ hx _ hyq hyx.symm
      have hb : MissingBase F Q x y z :=
        ⟨hu,h,fun _ ha => in_used ha,hx,hyq,hz,hyx.symm,hzx,hzy,hole⟩
      have hh := hb.strict hq hac hv hl
      exact ⟨hh.le,fun he => (hh.ne he).elim,layer_eq_card⟩
    · unfold MissingOne at h
      push Not at h
      obtain ⟨x,hx,y,hy,hn,hall⟩ := h
      have ht (z : α) (hz : z ∈ Q) (hzx : z ≠ x) (hzy : z ≠ y) :
          ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A :=
        by_contradiction (hall z hz hzx hzy)
      obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ {x,y} from fun hs => by
        have := (card_le_card hs).trans card_le_two;omega)
      obtain ⟨hzq,hzn⟩ := mem_sdiff.mp hz
      simp only [mem_insert,mem_singleton,not_or] at hzn
      obtain ⟨A,ha,hxa,hya,_⟩ := ht z hzq hzn.1 hzn.2
      exact through_pair_shadow hne hac hv hl
        (show ThroughPair F x y from ⟨mem_nbr.mpr ⟨hn.symm,A,ha,hxa,hya⟩,ht⟩)
  · refine one_middle_shadow (Q := Q) (fun _ ha => in_used ha) ?_ (by decide) hne hac hv hl
    intro A ha B hb hlt
    rw [card_sdiff_of_subset (show B ⊆ Q from in_used hb)]
    have := hl _ ha
    omega

theorem two_holes_necessary (h : ResidualFamily 3 F) :
    ∃ x ∈ usedPoints F, ∃ y ∈ usedPoints F, x ≠ y ∧
    ∃ z ∈ usedPoints F, z ≠ x ∧ z ≠ y ∧ Hole F x y z ∧
    ∃ w ∈ usedPoints F, w ≠ x ∧ w ≠ y ∧ Hole F x y w ∧ z ≠ w := by
  have hn : ¬ MissingAtMostOne F (usedPoints F) := fun hu =>
    h.not_layer ((linear_missing_shadow h.tight.nonempty h.ac h.vc h.large hu).2.mp h.tight.equal)
  unfold MissingAtMostOne at hn
  push Not at hn
  exact hn

end VCShadow.Sections
#print axioms VCShadow.Sections.linear_missing_shadow
#print axioms VCShadow.Sections.two_holes_necessary
