import PetalDegrees

/-! Bounds on the neighborhoods of exceptional points at a core vertex. -/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {F D : Finset (Finset α)}
    {t x y z w i j : α} {W : Finset α}

abbrev pointPair (F : Finset (Finset α)) (t z : α) := (F.memberSubfamily t).memberSubfamily z

theorem pair_mem {A : Finset α} (htz : t ≠ z) :
    A ∈ pointPair F t z ↔ insert t (insert z A) ∈ F ∧ t ∉ A ∧ z ∉ A := by
  simp only [pointPair,mem_memberSubfamily,mem_insert,not_or,htz,not_false_eq_true,true_and,and_assoc]

theorem common_member_disjoint (hac : IsAC F) (hl : Large 3 F) (ht : Tight 3 F)
    (he : z ∈ nbr t F) (hz : (F.nonMemberSubfamily z).Nonempty) :
    IsAC (pointPair F t z) ∧ Large 1 (pointPair F t z) ∧
    (thirds F t z).card < (pointPair F t z).card := by
  obtain ⟨A,ha⟩ := hz
  obtain ⟨hf,hn⟩ := mem_nonMemberSubfamily.mp ha
  refine ⟨link_ac (link_ac hac t) z,link_min (link_rank hl t) z,?_⟩
  rw [← third_link (mem_nbr.mp he).1.symm]
  exact two_point_loss ht ⟨A,hf,Or.inr hn⟩ he

theorem FanOrder.except_empty (h : FanOrder F t x y z w W) :
    (F.nonMemberSubfamily z).Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by rw [h.fan.five];decide)
  refine ⟨_,mem_nonMemberSubfamily.mpr ⟨h.fan.petals i hi,?_⟩⟩
  intro hh
  exact (mem_insert.mp hh).elim (fun e => h.z_out.2.2.2.2 (e.symm ▸ hi))
    (fun hz => disjoint_left.mp h.fan.disj hz (mem_insert_self _ _))

theorem FanOrder.except_used (h : FanOrder F t x y z w W) :
    usedPoints (pointPair F t z) = thirds F t z := third_link h.z_out.2.1.symm

theorem FanOrder.two_contact (h : FanOrder F t x y z w W) (hw : w ∈ thirds F t z) :
    z ∈ thirds F t w := by
  obtain ⟨_,_,A,ha,ht,hz,hw⟩ := mem_thirds.mp hw
  exact mem_thirds.mpr ⟨h.z_out.2.1,h.zw,A,ha,ht,hw,hz⟩

theorem FanOrder.pair_neighbors (h : FanOrder F t x y z w W)
    (_hi : i ∈ W) (hj : j ∈ nbr i (pointPair F t z)) :
    j ∈ thirds F t i ∧ j ≠ z ∧ j ≠ x ∧ j ≠ y := by
  obtain ⟨hji,A,ha,hiA,hjA⟩ := mem_nbr.mp hj
  obtain ⟨hf,ht,hz⟩ := (pair_mem h.z_out.2.1.symm).mp ha
  have hh := h.link_outside (show j ∈ thirds F t z by rw [← h.except_used];exact in_used ha hjA)
  have hnot : j ≠ x ∧ j ≠ y := by
    rcases mem_insert.mp hh with rfl | hjW
    · exact ⟨h.flip.z_out.2.2.1,h.flip.z_out.2.2.2.1⟩
    exact ⟨(h.outside hjW).2.2.1,(h.outside hjW).2.2.2.1⟩
  exact ⟨mem_thirds.mpr ⟨fun e => ht (e ▸ hjA),hji,_,hf,mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_of_mem hiA),mem_insert_of_mem (mem_insert_of_mem hjA)⟩,
    fun e => hz (e ▸ hjA),hnot⟩

theorem FanOrder.except_projection (h : FanOrder F t x y z w W) :
    shadow 2 (project w (pointPair F t z)) ⊆ within (petalGraph F t W) (contacts F t z W) := by
  intro E he
  obtain ⟨hc,A,ha,hEA⟩ := mem_shadow.mp he
  have huse : usedPoints (project w (pointPair F t z)) ⊆ contacts F t z W := by
    rw [project_support,h.except_used]
    intro i hi
    obtain ⟨hiw,hi⟩ := mem_erase.mp hi
    exact mem_inter.mpr ⟨(mem_insert.mp (h.link_outside hi)).resolve_left hiw,hi⟩
  have hEC := hEA.trans ((in_used ha).trans huse)
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
  obtain ⟨hzB,_⟩ := mem_memberSubfamily.mp hB
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shadow.mpr
    ⟨hc,_,hzB,hEA.trans ((erase_subset _ _).trans (subset_insert _ _))⟩,hEC.trans inter_subset_left⟩,hEC⟩

theorem FanOrder.common_neighbors (h : FanOrder F t x y z w W) :
    nbr w (pointPair F t z) ⊆ contacts F t z W ∩ contacts F t w W := by
  intro i hi
  obtain ⟨hiw,A,ha,hw,hiA⟩ := mem_nbr.mp hi
  obtain ⟨hf,ht,hz⟩ := (pair_mem h.z_out.2.1.symm).mp ha
  have hi1 : i ∈ thirds F t z := by rw [← h.except_used];exact in_used ha hiA
  have hi2 : i ∈ thirds F t w := mem_thirds.mpr ⟨fun e => ht (e ▸ hiA),hiw,
    _,hf,mem_insert_self _ _,mem_insert_of_mem (mem_insert_of_mem hw),
    mem_insert_of_mem (mem_insert_of_mem hiA)⟩
  have hiW := (mem_insert.mp (h.link_outside hi1)).resolve_left hiw
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨hiW,hi1⟩,mem_inter.mpr ⟨hiW,hi2⟩⟩

variable [Fintype α]

theorem FanOrder.except_degree (h : FanOrder F t x y z w W)
    (hi : i ∈ W) (hiL : i ∈ usedPoints (pointPair F t z)) :
    (nbr i (pointPair F t z)).card ≤ 3 := by
  have hic : i ∈ contacts F t z W := mem_inter.mpr ⟨hi,h.except_used ▸ hiL⟩
  have hz := (h.contact_iff hi).mp hic
  have hxy := h.fixed_points hi
  have hsub : nbr i (pointPair F t z) ⊆ ((thirds F t i).erase x).erase y \ {z} := by
    intro j hj
    obtain ⟨h1,h2,h3,h4⟩ := h.pair_neighbors hi hj
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨h4,mem_erase.mpr ⟨h3,h1⟩⟩,
      fun he => h2 (mem_singleton.mp he)⟩
  have hle := h.cap h.through (h.outside hi).1 (h.outside hi).2.1.symm
  have hy := mem_erase.mpr ⟨h.xy.symm,hxy.2⟩
  have hz' := mem_erase.mpr ⟨h.z_out.2.2.2.1,mem_erase.mpr ⟨h.z_out.2.2.1,hz⟩⟩
  have := card_erase_add_one hxy.1
  have := card_erase_add_one hy
  have hh := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hz')
  rw [card_singleton] at hh
  exact (card_le_card hsub).trans (by omega)

theorem FanOrder.except_count (h : FanOrder F t x y z w W) (he : z ∈ nbr t F) :
    (thirds F t z).card < (shadow 2 (pointPair F t z)).card := by
  obtain ⟨ha,hl,hc⟩ := common_member_disjoint h.fan.fails.ac h.fan.fails.large h.fan.tight
    he h.except_empty
  refine hc.trans_le (link_pairs_bound ha hl ?_)
  intro i j hj
  have hiL := (mem_filter.mp (nbr_symm.mp hj)).1
  have hjL := (mem_filter.mp hj).1
  have hm (a : α) (ha : a ∈ usedPoints (pointPair F t z)) :
      a = w ∨ a ∈ W := mem_insert.mp (h.link_outside (h.except_used ▸ ha))
  rcases hm i hiL with rfl | hi
  · have hjW := (hm j hjL).resolve_left (mem_nbr.mp hj).1
    exact Or.inr ((h.except_degree hjW hjL).trans (by decide))
  exact Or.inl ((h.except_degree hi hiL).trans (by decide))

end VCShadow.Sections
#print axioms VCShadow.Sections.FanOrder.except_count
