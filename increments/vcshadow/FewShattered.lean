import PhiShadowSharp

/-! A sharp estimate stated using only the number of shattered pairs. -/
namespace VCShadow.Sections
open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

theorem vc_of_few_pairs (h : (shatteredPairs F).card ≤ 2) : F.vcDim ≤ 2 := by
  apply vc_iff.mpr
  intro T ht
  by_contra! h3
  have hsub : T.powersetCard 2 ⊆ shatteredPairs F := by
    intro E he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    exact mem_filter.mpr ⟨mem_shatterer.mpr (ht.mono_right hs),hc⟩
  have he := (card_le_card hsub).trans h
  rw [card_powersetCard] at he
  exact (show ¬ Nat.choose 3 2 ≤ 2 by decide) ((Nat.choose_le_choose _ h3).trans he)

theorem at_most_two_shattered [Fintype α] (hac : IsAC F) (hl : Large 2 F)
    (h : (shatteredPairs F).card ≤ 2) : 2*F.card ≤ (shadow 2 F).card+2 := by
  rcases h.eq_or_lt with he | hlt
  · exact shat_eq_two_large2_shadow_sharp hac (vc_of_few_pairs he.le) hl he
  exact shat_le_one_large2_shadow hac hl (by omega)

def twoWitness : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,4},{0,2,5}}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem two_witness : IsAC twoWitness ∧ Large 2 twoWitness ∧
    (shatteredPairs twoWitness).card = 2 ∧
    twoWitness.card = 6 ∧ (shadow 2 twoWitness).card = 10 := by
  have h : ∀ A ∈ twoWitness, A.card = 3 := by decide +kernel
  refine ⟨fun A ha B hb hs => eq_of_subset_of_card_le hs ((h B hb).trans (h A ha).symm).le,
    fun A ha => (h A ha).ge,?_⟩
  decide +kernel

end VCShadow.Sections
#print axioms VCShadow.Sections.at_most_two_shattered
#print axioms VCShadow.Sections.two_witness
