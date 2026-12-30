import OneAttachment

/-! The two exceptional points must occur together in too many exchanges. -/
namespace VCShadow.Sections
open Finset FiveGraph

private theorem joint_arithmetic (m p q b a s u c d r v : ℕ)
    (hbal : m+p+q+b+3 ≤ a+s+u+c+d)
    (ha : a ≤ m) (hc : c ≤ r+v) (hr : r ≤ 1) (hv : v ≤ 1)
    (hs : (p = 0 → s = 0) ∧ (0 < p → s+r ≤ p))
    (hu : (q = 0 → u = 0) ∧ (0 < q → u+v ≤ q))
    (hd : 0 < d → 0 < p ∧ 0 < q ∧ b = 1) : 4 ≤ d := by
  have hs' : s ≤ p := by
    rcases Nat.eq_zero_or_pos p with he | he
    · exact (hs.1 he).le.trans (Nat.zero_le _)
    have := hs.2 he
    omega
  have hu' : u ≤ q := by
    rcases Nat.eq_zero_or_pos q with he | he
    · exact (hu.1 he).le.trans (Nat.zero_le _)
    have := hu.2 he
    omega
  obtain ⟨hp,hq,hb⟩ := hd (by omega)
  have := hs.2 hp
  have := hu.2 hq
  omega

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {t x y z w : α} {W : Finset α}

theorem FanOrder.joint_present (h : FanOrder F t x y z w W)
    (hne : (pointPair (offRows (twins t x F) y) z w).Nonempty) :
    (reach (twins t x F) y z w).Nonempty ∧
    (reach (twins t x F) y w z).Nonempty ∧
    w ∈ nbr z (project y (twins t x F)) ∧
    t ∈ thirds F z w ∧ x ∈ thirds F z w := by
  obtain ⟨A,ha⟩ := hne
  obtain ⟨hG,hz,hw⟩ := (pair_mem h.zw).mp ha
  have hD := (mem_nonMemberSubfamily.mp hG).1
  have hP := omit_project _ _ hG
  obtain ⟨_,_,ht,hx⟩ := twins_lift h.fan.fails.ac hD
  have hsize := twins_rank (k := 2) h.fan.fails.ac h.fan.fails.large t x _ hD
  rw [card_insert_of_notMem (by simp [h.zw,hz]),card_insert_of_notMem hw] at hsize
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hiz : i ≠ z := fun e => hz (e ▸ hi)
  have hiw : i ≠ w := fun e => hw (e ▸ hi)
  have hiR : i ∈ insert z (insert w A) := mem_insert_of_mem (mem_insert_of_mem hi)
  have hwR : w ∈ insert z (insert w A) := mem_insert_of_mem (mem_insert_self _ _)
  have hzR : z ∈ insert z (insert w A) := mem_insert_self _ _
  exact ⟨⟨i,mem_erase.mpr ⟨hiw,mem_nbr.mpr ⟨hiz,_,hP,hzR,hiR⟩⟩⟩,
    ⟨i,mem_erase.mpr ⟨hiz,mem_nbr.mpr ⟨hiw,_,hP,hwR,hiR⟩⟩⟩,
    mem_nbr.mpr ⟨h.zw.symm,_,hP,hzR,hwR⟩,
    mem_thirds.mpr ⟨h.z_out.2.1.symm,h.flip.z_out.2.1.symm,_,ht,mem_insert_of_mem hzR,
      mem_insert_of_mem hwR,mem_insert_self _ _⟩,
    mem_thirds.mpr ⟨h.z_out.2.2.1.symm,h.flip.z_out.2.2.1.symm,_,hx,
      mem_insert_of_mem hzR,mem_insert_of_mem hwR,mem_insert_self _ _⟩⟩

variable [Fintype α]

theorem FanOrder.solo_account (h : FanOrder F t x y z w W)
    (hc : ∀ X ⊆ contacts F t z W, X.Nonempty →
      (within (petalGraph F t W) X).card + rebate (petalGraph F t W) (contacts F t z W) ≤ X.card) :
    let p := (reach (twins t x F) y z w).card
    let s := (solo (offRows (twins t x F) y) z w).card
    (p = 0 → s = 0) ∧ (0 < p → s + rebate (petalGraph F t W) (contacts F t z W) ≤ p) := by
  constructor
  · intro he
    have hle := h.solo_cost
    rw [card_eq_zero.mp he] at hle
    have h0 : within (petalGraph F t W) ∅ = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro e hh
      obtain ⟨hE,hsub⟩ := mem_filter.mp hh
      have := (mem_powersetCard.mp (shadow_graph_sub F t W hE)).2
      have := card_le_card hsub
      rw [card_empty] at this
      omega
    rw [h0,card_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  intro hp
  exact (Nat.add_le_add_right h.solo_cost _).trans (hc _ h.reach_sub (card_pos.mp hp))

theorem FanOrder.joint_many (h : FanOrder F t x y z w W) (he : z ∈ nbr t F) :
    4 ≤ (pointPair (offRows (twins t x F) y) z w).card := by
  obtain ⟨htri,hA,hB⟩ := h.together_bounds (h.force_joint he)
  exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ _ (h.star.balance h.zw)
    h.apex_count ((h.ordinary_count he).trans htri) (rebate_le _ _) (rebate_le _ _)
    (h.solo_account hA) (h.flip.solo_account hB) (fun hd => by
      obtain ⟨hp,hq,hw,_⟩ := h.joint_present (card_pos.mp hd)
      exact ⟨card_pos.mpr hp,card_pos.mpr hq,if_pos hw⟩)

theorem FanOrder.impossible_contact (h : FanOrder F t x y z w W) (he : z ∈ nbr t F) : False := by
  let J := pointPair (offRows (twins t x F) y) z w
  have hh : 4 ≤ J.card := h.joint_many he
  obtain ⟨_,_,_,ht,hx⟩ := h.joint_present (card_pos.mp (show 0 < J.card by omega))
  have hy := (h.switch.joint_present
    (card_pos.mp (lt_of_lt_of_le (by decide) (h.switch.joint_many he)))).2.2.2.2
  have hthree : ({t,x,y} : Finset α) ⊆ thirds F z w :=
    insert_subset_iff.mpr ⟨ht,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩
  have hsub : usedPoints J ⊆ thirds F z w \ {t,x,y} := by
    intro i hi
    obtain ⟨hiW,hiz⟩ := mem_inter.mp (h.joint_support hi)
    exact mem_sdiff.mpr ⟨hiz,(h.fan.in_ordinary.mp hiW).2.1⟩
  have hc := h.cap h.z_out.1 h.flip.z_out.1 h.zw
  have hu : (usedPoints J).card ≤ 3 := by
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset hthree,(mem_shadow.mp h.fan.core).1]
    omega
  have ha : IsAC J := link_ac (link_ac (h.star.ac.subfamily (omit_sub _ y)) z) w
  exact (show ¬ 4 ≤ (3:ℕ) by decide) (hh.trans (small_ac ha hu))

end VCShadow.Sections
#print axioms VCShadow.Sections.FanOrder.joint_many
#print axioms VCShadow.Sections.FanOrder.impossible_contact
