import StrictMarks

/-! One full-codegree pair suffices at d=3 on arbitrary support. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y : α}

omit [Fintype α] in
theorem ThroughPair.in_link (hp : ThroughPair F x y) (hl : Large 3 F) :
    rest x y F ⊆ usedPoints (twins x y (shadow 3 F)) := by
  intro z hz
  obtain ⟨hzy,hh⟩ := mem_erase.mp hz
  obtain ⟨hzx,hzu⟩ := mem_erase.mp hh
  obtain ⟨A,ha,hxa,hya,hza⟩ := hp.2 z hzu hzx hzy
  exact shadow_twins_support (by decide : 1 ≤ 2) hl (mem_nbr.mp hp.1).1.symm
    ha hxa hya hza hzx hzy

theorem through_pair_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hp : ThroughPair F x y) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hlt : F.card < (shadow 3 F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hbad := le_of_not_gt hlt
  by_cases hq : 5 ≤ (usedPoints F).card
  · obtain ⟨hn,A,ha,hx,hy⟩ := mem_nbr.mp hp.1
    have hx' := in_used ha hx
    have hy' := in_used ha hy
    have hrest : 3 ≤ (rest x y F).card := by
      unfold rest
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn,hy'⟩),card_erase_of_mem hx']
      omega
    have hs := hp.in_link hl
    have hk : 2 ≤ (twins x y (shadow 3 F)).card := by
      by_contra! hsmall
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (rest x y F).card by omega)
      obtain ⟨T,ht,_⟩ := mem_used.mp (hs hz)
      have hsub : rest x y F ⊆ T := by
        intro i hi
        obtain ⟨U,hu,hiu⟩ := mem_used.mp (hs hi)
        have he := card_le_one.mp (show (twins x y (shadow 3 F)).card ≤ 1 by omega)
          _ hu _ ht
        exact he ▸ hiu
      obtain ⟨hxt,_,hmem,_⟩ := twins_lift (shadow_ac _ _) ht
      have htc := (mem_shadow.mp hmem).1
      rw [card_insert_of_notMem hxt] at htc
      have := card_le_card hsub
      omega
    have h0 := through_pair_slack hac hv hl hp
    have h1 := cut_identity hac x y
    have h2 := cut_identity (shadow_ac 3 F) x y
    have hd : (twins x y F).Nonempty := card_pos.mp (by omega)
    have hh := through_pair_exact_cut hac hv hl hp hd
    have hge : (twins x y (shadow 3 F)).card ≤ (twins x y F).card := by omega
    obtain ⟨hle,hiff⟩ := dimension_two_shadow hd (twins_ac hac x y)
      (double_vc (project_vc hv x) y) (twins_rank hac hl x y)
    have hsub := shadow_twins (k := 2) hac x y
    have he := eq_of_subset_of_card_le hsub (hge.trans hle)
    obtain ⟨s,Q,hsc,hqc,hD⟩ := hiff.mp
      (le_antisymm hle ((card_le_card hsub).trans hge))
    have hK : twins x y (shadow 3 F) = Q.powersetCard 2 := by
      rw [← he,hD,layer_shadow hsc.le (by omega)]
    have hsup : rest x y F ⊆ Q := by
      intro i hi
      obtain ⟨T,ht,hiT⟩ := mem_used.mp (hs hi)
      rw [hK] at ht
      exact (mem_powersetCard.mp ht).1 hiT
    refine hub_shadow hne hac hv hl (through_hub hp ?_)
    intro T ht
    rw [hK]
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans hsup,
      (mem_powersetCard.mp ht).2⟩
  · refine one_middle_shadow (Q := usedPoints F) (fun _ ha => in_used ha) ?_
      (by decide) hne hac hv hl
    intro A _ B hb _
    rw [card_sdiff_of_subset (in_used hb)]
    have := hl B hb
    omega

theorem missing_through_every_pair (h : ResidualFamily 3 F)
    (_hx : x ∈ usedPoints F) (_hy : y ∈ usedPoints F) (hn : x ≠ y) :
    ∃ z ∈ usedPoints F, z ≠ x ∧ z ≠ y ∧ ({x,y,z} : Finset α) ∉ shadow 3 F := by
  by_contra! hall
  have hrest := h.support
  have hh : ¬ usedPoints F ⊆ {x,y} := fun hsub => by
    have := (card_le_card hsub).trans card_le_two;omega
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr hh
  obtain ⟨hz',hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  have aux (w : α) (hw : w ∈ usedPoints F) (hwx : w ≠ x) (hwy : w ≠ y) :
      ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ w ∈ A := by
    obtain ⟨_,A,ha,hsub⟩ := mem_shadow.mp (hall w hw hwx hwy)
    simp only [insert_subset_iff,singleton_subset_iff] at hsub
    exact ⟨A,ha,hsub⟩
  obtain ⟨A,ha,hxa,hya,_⟩ := aux z hz' hzn.1 hzn.2
  have he := mem_nbr.mpr ⟨hn.symm,A,ha,hxa,hya⟩
  exact residual_no_full_pair h (show ThroughPair F x y from ⟨he,aux⟩)

end VCShadow.Sections
#print axioms VCShadow.Sections.through_pair_shadow
#print axioms VCShadow.Sections.missing_through_every_pair
