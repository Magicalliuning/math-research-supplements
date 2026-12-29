import TripleHub

/-! Both conclusions at d=3 assuming only one complete link of the 3-shadow. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x : α} {Q : Finset α}

theorem TripleHub.layer (h : TripleHub F Q x) (hl : Large 3 F)
    (hac : IsAC F) (hv : F.vcDim ≤ 3) (hq : 5 ≤ Q.card)
    (hbad : (shadow 3 F).card ≤ F.card) : Layer 3 F := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q.erase x).card by
    rw [card_erase_of_mem h.1]; omega)
  obtain ⟨hyx,hyq⟩ := mem_erase.mp hy
  have h7 := (h.pair_layer hl hac hv hq hbad hyq hyx).1
  have hfull : Q.powersetCard (Q.card - 3) ⊆ F := by
    intro R hr
    obtain ⟨hrq,hrc⟩ := mem_powersetCard.mp hr
    by_cases hx : x ∈ R
    · obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ R from fun hh => by
        have := card_le_card hh; omega)
      obtain ⟨hzq,hzr⟩ := mem_sdiff.mp hz
      have hzx : z ≠ x := fun he => hzr (he.symm ▸ hx)
      have ht : R.erase x ∈ twins x z F := by
        rw [(h.pair_layer hl hac hv hq hbad hzq hzx).2]
        exact mem_powersetCard.mpr
          ⟨subset_erase.mpr ⟨erase_subset_erase _ hrq,fun hh => hzr (mem_erase.mp hh).2⟩,
            by rw [card_erase_of_mem hx,hrc]; omega⟩
      have hf := (twins_lift hac ht).2.2.1
      rwa [insert_erase hx] at hf
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
      have hzx : z ≠ x := fun he => hx (he ▸ hz)
      have ht : R.erase z ∈ twins x z F := by
        rw [(h.pair_layer hl hac hv hq hbad (hrq hz) hzx).2]
        exact mem_powersetCard.mpr
          ⟨erase_subset_erase _ (subset_erase.mpr ⟨hrq,hx⟩),
            by rw [card_erase_of_mem hz,hrc]; omega⟩
      have hf := (twins_lift hac ht).2.2.2
      rwa [insert_erase hz] at hf
  exact ⟨Q.card-3,Q,by omega,by omega,eq_of_layer_subset hac hv (by omega) (by omega) hfull⟩

theorem hub_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (h : TripleHub F Q x) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hq : 5 ≤ Q.card
  · by_cases hlt : F.card < (shadow 3 F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL := h.layer hl hac hv hq (le_of_not_gt hlt)
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩
  · refine one_middle_shadow h.2.1 ?_ (by decide) hne hac hv hl
    intro A _ B hb _
    rw [card_sdiff_of_subset (h.2.1 _ hb)]
    have := hl B hb
    omega

theorem missing_through_each_point (h : ResidualFamily 3 F)
    (hx : x ∈ usedPoints F) :
    ∃ S ⊆ usedPoints F, S.card = 3 ∧ x ∈ S ∧ S ∉ shadow 3 F := by
  by_contra! hn
  have hh : TripleHub F (usedPoints F) x := ⟨hx,fun _ ha => in_used ha,hn⟩
  exact h.not_layer ((hub_shadow h.tight.nonempty h.ac h.vc h.large hh).2.mp h.tight.equal)

end VCShadow.Sections
#print axioms VCShadow.Sections.TripleHub.pair_layer
#print axioms VCShadow.Sections.hub_shadow
#print axioms VCShadow.Sections.missing_through_each_point
