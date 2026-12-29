import NearRemoval

/-! Small support estimates and the form of an overloaded link. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {u v : α} {Q : Finset α}

theorem small_link (hac : IsAC F) (hl : Large 1 F) (h : (usedPoints F).card ≤ 3) :
    F.card ≤ (usedPoints F).card ∧ F.card ≤ (shadow 2 F).card := by
  have h3 := small_ac hac h
  by_cases hL : ∃ A ∈ F, 3 ≤ A.card
  · obtain ⟨A,ha,hle⟩ := hL
    have hh : A.powersetCard 2 ⊆ shadow 2 F :=
      fun _ ht => mem_shadow.mpr ⟨(mem_powersetCard.mp ht).2,A,ha,(mem_powersetCard.mp ht).1⟩
    have hle' := card_le_card hh
    rw [card_powersetCard] at hle'
    exact ⟨h3.trans (hle.trans (card_le_card (in_used ha))),
      h3.trans ((show 3 ≤ Nat.choose 3 2 by decide).trans
        ((Nat.choose_le_choose _ hle).trans hle'))⟩
  push Not at hL
  have hm (A : Finset α) (ha : A ∈ F) : A.card = 2 := by
    have := hl A ha
    have := hL A ha
    omega
  have hle := card_le_card (show F ⊆ (usedPoints F).powersetCard 2 from
    fun A ha => mem_powersetCard.mpr ⟨in_used ha,hm A ha⟩)
  rw [card_powersetCard] at hle
  refine ⟨hle.trans ?_,card_le_card (fun A ha => mem_shadow.mpr ⟨hm A ha,A,ha,Subset.rfl⟩)⟩
  generalize (usedPoints F).card = k at *
  interval_cases k <;> decide

theorem shadow_pair_floor (hl : Large 2 F) (hne : F.Nonempty) : 3 ≤ (shadow 2 F).card := by
  obtain ⟨A,ha⟩ := hne
  have hh : A.powersetCard 2 ⊆ shadow 2 F :=
    fun _ ht => mem_shadow.mpr ⟨(mem_powersetCard.mp ht).2,A,ha,(mem_powersetCard.mp ht).1⟩
  have hle := card_le_card hh
  rw [card_powersetCard] at hle
  exact (show 3 ≤ Nat.choose 3 2 by decide).trans ((Nat.choose_le_choose _ (hl _ ha)).trans hle)

theorem omit_used (F : Finset (Finset α)) (u : α) :
    usedPoints (F.nonMemberSubfamily u) ⊆ (usedPoints F).erase u := by
  intro i hi
  obtain ⟨A,ha,hia⟩ := mem_used.mp hi
  obtain ⟨hf,hn⟩ := mem_nonMemberSubfamily.mp ha
  exact mem_erase.mpr ⟨fun e => hn (e ▸ hia),in_used hf hia⟩

theorem short_three (hl : Large 2 F) (hs : (usedPoints F).card ≤ 3) : F.card ≤ 1 := by
  have he (A : Finset α) (ha : A ∈ F) := eq_of_subset_of_card_le (in_used ha)
    (hs.trans (hl _ ha))
  exact card_le_one.mpr fun _ ha _ hb => (he _ ha).trans (he _ hb).symm

theorem four_gap (hac : IsAC F) (hl : Large 2 F) (hne : F.Nonempty)
    (hs : (usedPoints F).card ≤ 4) : F.card+2 ≤ (shadow 2 F).card := by
  obtain ⟨A,ha⟩ := hne
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by have := hl _ ha;omega)
  have hu := card_erase_add_one (in_used ha hi)
  have hk := card_le_card (omit_used F i)
  have hn : nbr i F ⊆ (usedPoints F).erase i := fun _ h =>
    mem_erase.mpr ⟨(mem_nbr.mp h).1,(mem_filter.mp h).1⟩
  have hk' := card_le_card hn
  have hc := card_memberSubfamily_add_card_nonMemberSubfamily i F
  have hq : (usedPoints (F.memberSubfamily i)).card ≤ 3 := by rw [link_support];omega
  obtain ⟨h1,h2⟩ := small_link (link_ac hac i) (link_min hl i) hq
  rw [link_support] at h1
  have := pair_count i F
  rcases (F.nonMemberSubfamily i).eq_empty_or_nonempty with h | h
  · have hsub : F.memberSubfamily i ⊆ project i F := fun _ ha =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp ha).2,Or.inr (mem_memberSubfamily.mp ha).1⟩
    have := h2.trans (card_le_card (shadow_mono hsub))
    have := shadow_pair_floor hl ⟨A,ha⟩
    rw [h,card_empty] at hc
    omega
  · have hl' := hl.subfamily (omit_sub F i)
    have := short_three hl' (by omega)
    have := (shadow_pair_floor hl' h).trans (card_le_card (shadow_mono (omit_project F i)))
    omega

theorem dense_four (hac : IsAC F) (hl : Large 1 F) (hs : (usedPoints F).card ≤ 4)
    (hh : (usedPoints F).card < F.card) :
    (usedPoints F).card = 4 ∧ F ⊆ (usedPoints F).powersetCard 2 := by
  have he : (usedPoints F).card = 4 := by
    by_contra hn
    exact hh.not_ge (small_link hac hl (by omega)).1
  refine ⟨he,?_⟩
  intro A ha
  apply mem_powersetCard.mpr
  refine ⟨in_used ha,?_⟩
  have hA := hl _ ha
  by_contra hn
  have h3 : 3 ≤ A.card := by omega
  by_cases htop : usedPoints F ⊆ A
  · have he' : F.card ≤ 1 := card_le_one.mpr fun B hb C hc =>
      (hac _ hb _ ha ((in_used hb).trans htop)).trans (hac _ hc _ ha ((in_used hc).trans htop)).symm
    omega
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr htop
  obtain ⟨hu,hiA⟩ := mem_sdiff.mp hi
  have hcount := card_erase_add_one hu
  have he' := eq_of_subset_of_card_le (subset_erase.mpr ⟨in_used ha,hiA⟩) (by omega)
  have hb : (F.nonMemberSubfamily i).card ≤ 1 := by
    have eq (B : Finset α) (hb : B ∈ F.nonMemberSubfamily i) : B = A := by
      obtain ⟨hf,hn'⟩ := mem_nonMemberSubfamily.mp hb
      exact hac _ hf _ ha ((subset_erase.mpr ⟨in_used hf,hn'⟩).trans he'.symm.subset)
    exact card_le_one.mpr fun _ h _ h' => (eq _ h).trans (eq _ h').symm
  have hs' : nbr i F ⊆ (usedPoints F).erase i := fun _ h =>
    mem_erase.mpr ⟨(mem_nbr.mp h).1,(mem_filter.mp h).1⟩
  have ht := small_ac (link_ac hac i) (by rw [link_support];exact (card_le_card hs').trans (by omega))
  have := card_memberSubfamily_add_card_nonMemberSubfamily i F
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.dense_four
