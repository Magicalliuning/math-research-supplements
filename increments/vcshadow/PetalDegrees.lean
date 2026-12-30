import PetalGraph

/-! The degree constraints in the five-point graph certificate. -/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {t x y z w i : α} {W : Finset α}

theorem third_nbr (F : Finset (Finset α)) (hti : t ≠ i) :
    nbr i (F.memberSubfamily t) = thirds F t i := by
  rw [← link_support,third_link hti]

theorem shadow_graph_sub (F : Finset (Finset α)) (t : α) (W : Finset α) :
    petalGraph F t W ⊆ W.powersetCard 2 := by
  intro E he
  obtain ⟨hs,hW⟩ := mem_filter.mp he
  exact mem_powersetCard.mpr ⟨hW,(mem_shadow.mp hs).1⟩

theorem FanOrder.contact_iff (h : FanOrder F t x y z w W) (hi : i ∈ W) :
    i ∈ contacts F t z W ↔ z ∈ thirds F t i := by
  obtain ⟨_,hit,_,_,hiz,_⟩ := h.outside hi
  rw [contacts,mem_inter,mem_thirds,mem_thirds]
  exact ⟨fun hh => by
    obtain ⟨_,_,_,A,ha,ht,hz,hiA⟩ := hh
    exact ⟨h.z_out.2.1,hiz.symm,A,ha,ht,hiA,hz⟩,fun hh => by
    obtain ⟨_,_,A,ha,ht,hiA,hz⟩ := hh
    exact ⟨hi,hit,hiz,A,ha,ht,hz,hiA⟩⟩

theorem FanOrder.fixed_points (h : FanOrder F t x y z w W) (hi : i ∈ W) :
    x ∈ thirds F t i ∧ y ∈ thirds F t i := by
  obtain ⟨_,_,hix,hiy,_⟩ := h.outside hi
  exact ⟨mem_thirds.mpr ⟨h.tx.symm,hix.symm,_,h.fan.petals _ hi,by simp,by simp,by simp⟩,
    mem_thirds.mpr ⟨h.ty.symm,hiy.symm,_,h.fan.petals _ hi,by simp,by simp,by simp⟩⟩

theorem FanOrder.x_out (h : FanOrder F t x y z w W) : x ∉ W :=
  fun hi => (h.outside hi).2.2.1 rfl

theorem FanOrder.link_outside (h : FanOrder F t x y z w W) :
    thirds F t z ⊆ insert w W := by
  intro i hi
  obtain ⟨hit,hiz,A,ha,ht,hz,hiA⟩ := mem_thirds.mp hi
  by_cases hiw : i = w
  · exact mem_insert.mpr (Or.inl hiw)
  have hix : i ≠ x := fun e => h.fan.excludes (x := t) (y := x) (by simp)
    (by simp) h.tx (z := z) (by simp) ⟨A,ha,ht,e ▸ hiA,hz⟩
  have hiy : i ≠ y := fun e => h.fan.excludes (x := t) (y := y) (by simp)
    (by simp) h.ty (z := z) (by simp) ⟨A,ha,ht,e ▸ hiA,hz⟩
  exact mem_insert_of_mem (h.fan.in_ordinary.mpr ⟨in_used ha hiA,
    by simp [hit,hix,hiy],by simp [hiz,hiw]⟩)

theorem FanOrder.seen_only (h : FanOrder F t x y z w W)
    (hn : w ∉ thirds F t z) : thirds F t z = contacts F t z W := by
  ext i
  exact ⟨fun hi => mem_inter.mpr
    ⟨(mem_insert.mp (h.link_outside hi)).resolve_left (fun e => hn (e ▸ hi)),hi⟩,
    fun hi => (mem_inter.mp hi).2⟩

theorem FanOrder.seen_both (h : FanOrder F t x y z w W)
    (hw : w ∈ thirds F t z) : thirds F t z = insert w (contacts F t z W) := by
  ext i
  constructor
  · intro hi
    rcases mem_insert.mp (h.link_outside hi) with he | hh
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_inter.mpr ⟨hh,hi⟩)
  intro hi
  rcases mem_insert.mp hi with rfl | hh
  · exact hw
  exact (mem_inter.mp hh).2

theorem FanOrder.contact_size (h : FanOrder F t x y z w W) (hz : z ∈ nbr t F) :
    4 ≤ (thirds F t z).card := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < W.card by rw [h.fan.five]; decide)
  refine tight_thirds_min h.fan.tight h.fan.fails.ac h.fan.fails.large ?_ hz
  have hzT : z ∉ ({t,x,y} : Finset α) :=
    fun hh => disjoint_left.mp h.fan.disj hh (mem_insert_self _ _)
  exact ⟨_,h.fan.petals _ hj,Or.inr (fun hh => (mem_insert.mp hh).elim
    (fun e => h.z_out.2.2.2.2 (e.symm ▸ hj)) hzT)⟩

variable [Fintype α]

theorem FanOrder.fits (h : FanOrder F t x y z w W) :
    Admissible W (contacts F t z W) (contacts F t w W) (petalGraph F t W) := by
  refine ⟨shadow_graph_sub _ _ _,h.edges,inter_subset_left,inter_subset_left,?_⟩
  intro i hi
  refine ⟨h.positive hi,?_⟩
  obtain ⟨hiu,hit,_⟩ := h.outside hi
  have h6 := h.cap h.through hiu hit.symm
  let S := W ∩ thirds F t i
  have h1 : insert x (insert y S) ⊆ thirds F t i :=
    insert_subset_iff.mpr ⟨(h.fixed_points hi).1,insert_subset_iff.mpr
      ⟨(h.fixed_points hi).2,inter_subset_right⟩⟩
  have hx : x ∉ insert y S := fun hh => (mem_insert.mp hh).elim h.xy
    (fun hs => h.x_out (mem_inter.mp hs).1)
  have hy : y ∉ S := fun hh => h.switch.x_out (mem_inter.mp hh).1
  have hz : z ∉ insert x (insert y S) := fun hh =>
    (mem_insert.mp hh).elim h.z_out.2.2.1 (fun hh' => (mem_insert.mp hh').elim
      h.z_out.2.2.2.1 (fun hs => h.z_out.2.2.2.2 (mem_inter.mp hs).1))
  have hw : w ∉ insert x (insert y S) := fun hh =>
    (mem_insert.mp hh).elim h.flip.z_out.2.2.1 (fun hh' => (mem_insert.mp hh').elim
      h.flip.z_out.2.2.2.1 (fun hs => h.flip.z_out.2.2.2.2 (mem_inter.mp hs).1))
  have hd : degree (petalGraph F t W) i = S.card := by
    rw [petal_degree F t hi,third_nbr F hit.symm]
  rw [hd]
  by_cases hzi : i ∈ contacts F t z W
  · rw [if_pos hzi]
    have hz' := insert_subset_iff.mpr ⟨(h.contact_iff hi).mp hzi,h1⟩
    by_cases hwi : i ∈ contacts F t w W
    · rw [if_pos hwi]
      have hle := card_le_card (insert_subset_iff.mpr ⟨(h.flip.contact_iff hi).mp hwi,hz'⟩)
      rw [card_insert_of_notMem (show w ∉ insert z (insert x (insert y S)) by
        simp only [mem_insert,not_or]; exact ⟨h.zw.symm,by simpa only [mem_insert,not_or] using hw⟩),
        card_insert_of_notMem hz,card_insert_of_notMem hx,card_insert_of_notMem hy] at hle
      omega
    rw [if_neg hwi]
    have hle := card_le_card hz'
    rw [card_insert_of_notMem hz,card_insert_of_notMem hx,card_insert_of_notMem hy] at hle
    omega
  rw [if_neg hzi]
  by_cases hwi : i ∈ contacts F t w W
  · rw [if_pos hwi]
    have hle := card_le_card (insert_subset_iff.mpr ⟨(h.flip.contact_iff hi).mp hwi,h1⟩)
    rw [card_insert_of_notMem hw,card_insert_of_notMem hx,card_insert_of_notMem hy] at hle
    omega
  rw [if_neg hwi]
  have hle := card_le_card h1
  rw [card_insert_of_notMem hx,card_insert_of_notMem hy] at hle
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.FanOrder.fits
