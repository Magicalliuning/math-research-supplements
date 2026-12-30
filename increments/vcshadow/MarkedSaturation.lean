import SixGap
import BoundaryMark

/-! Saturation on the neighbors of a marked point. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {P F : Finset (Finset α)}
    {Q U : Finset α} {z : α} {r : ℕ}

theorem one_on_container (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 1)
    (hl : Large 1 F) (hs : usedPoints F ⊆ Q) (he : Q.card ≤ F.card) :
    ∃ r, 1 < r ∧ Q.card = r+1 ∧ F = Q.powersetCard r := by
  have hng : NoGap 1 F := by
    intro S μ h
    have := card_pos.mpr h.1
    have := h.2.1
    omega
  obtain ⟨hle,hiff⟩ := noGap_shadow (by decide) hne hac hv hl hng
  have hh := card_le_card hs
  rw [singletons] at hle hiff
  obtain ⟨s,B,hr,hb,hF⟩ := hiff.mp (by omega)
  have hB : B ⊆ Q := by
    intro i hi
    obtain ⟨A,hA,hAB,hAc⟩ := exists_subsuperset_card_eq (n := s)
      (singleton_subset_iff.mpr hi) (by rw [card_singleton];omega) (by omega)
    exact hs (in_used (show A ∈ F by rw [hF];exact mem_powersetCard.mpr ⟨hAB,hAc⟩)
      (singleton_subset_iff.mp hA))
  have hcount : F.card = B.card := by
    rw [hF,card_powersetCard,hb]
    have h := Nat.choose_symm (show 1 ≤ s+1 by omega)
    rwa [show s+1-1 = s by omega,Nat.choose_one_right] at h
  have hq := eq_of_subset_of_card_le hB (by omega)
  exact ⟨s,hr,hq ▸ hb,hq ▸ hF⟩

omit [Fintype α] in
theorem saturated_member (hv : P.vcDim ≤ 2)
    (hac : IsAC (P.memberSubfamily z)) (hr : 1 < r) (hq : Q.card = r+1)
    (hs : Q.powersetCard r ⊆ P.memberSubfamily z)
    (hfree : ∀ T ⊆ Q, T.card = 2 → (P.nonMemberSubfamily z).Shatters T) :
    P.memberSubfamily z = Q.powersetCard r := by
  refine Subset.antisymm ?_ hs
  intro A ha
  by_cases h : r ≤ (Q ∩ A).card
  · obtain ⟨B,hb,hc⟩ := exists_subset_card_eq h
    have hB := mem_powersetCard.mpr ⟨hb.trans inter_subset_left,hc⟩
    exact hac _ (hs hB) _ ha (hb.trans inter_subset_right) ▸ hB
  have := card_sdiff_add_card_inter Q A
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show 2 ≤ (Q \ A).card by omega)
  have htq := ht.trans sdiff_subset
  exfalso
  refine no_common_trace hv htc ?_ (hfree T htq htc)
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hpos
  · exact ⟨A,ha,disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hi)).2 hj)⟩
  obtain ⟨B,hB,hbe⟩ := layer_nonempty_trace hr hq htq htc hS hpos
  exact ⟨B,hs hB,hbe⟩

theorem marked_saturation (hm : Marked P U) (hv : P.vcDim ≤ 2)
    (he : P.card = 1 + U.card + (shadow 2 P).card)
    (hn : z ∉ U) (hpos : (U ∩ nbr z P).Nonempty)
    (hac : IsAC (P.memberSubfamily z)) (hl : Large 1 (P.memberSubfamily z)) :
    P.memberSubfamily z = double z P ∧
    (P.memberSubfamily z).card ≤ (nbr z P).card := by
  have heq := mark_double_size hm hv he hn
  have hne := card_pos.mp ((card_pos.mpr hpos).trans_eq heq.symm)
  have hsub : double z P ⊆ P.memberSubfamily z := inter_subset_left
  obtain ⟨r,hr,hq,hD⟩ := one_on_container hne (hac.subfamily hsub)
    (double_vc hv z) (hl.subfamily hsub) (mark_double_subset hm) heq.ge
  have hz : z ∈ usedPoints P := by
    obtain ⟨i,hi⟩ := hpos
    obtain ⟨_,A,ha,hz,_⟩ := mem_nbr.mp (mem_inter.mp hi).2
    exact in_used ha hz
  have hsat : P.memberSubfamily z = double z P := by
    rw [hD]
    apply saturated_member hv hac hr hq (hD ▸ hsub)
    intro T ht htc
    obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq ht
      (show T.card ≤ r by omega) (by omega)
    have ha : A ∈ double z P := by rw [hD];exact mem_powersetCard.mpr ⟨hAQ,hAc⟩
    exact paid_off_mark (marked_is_paid hm hv he) hz hn
      (mem_shadow.mpr ⟨htc,A,(mem_double.mp ha).2.1,hA⟩) (ht.trans inter_subset_left)
  exact ⟨hsat,by rw [hsat,heq];exact card_le_card inter_subset_right⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.marked_saturation
