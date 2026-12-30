import ExchangeAccounting

/-! Bounds for the four sections away from the opposite core point. -/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {F D H : Finset (Finset α)}
    {t x y z w i : α} {W : Finset α}

theorem base_below (D : Finset (Finset α)) (y z w : α) :
    baseEdges D y z w ⊆ shadow 2 D :=
  (below_project _ w _).trans ((below_project _ z _).trans (below_project _ y _))

theorem small_triangles (hl : Large 2 D) (hu : usedPoints D ⊆ W)
    (hh : shadow 2 D ⊆ H) (ht : (triplesIn H W).card ≤ 2) :
    D.card ≤ (triplesIn H W).card := by
  have ha (A : Finset α) (hA : A ∈ D) : A.powersetCard 3 ⊆ triplesIn H W := by
    intro R hr
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans ((in_used hA).trans hu),hc⟩,?_⟩
    intro e he
    obtain ⟨her,hec⟩ := mem_powersetCard.mp he
    exact hh (mem_shadow.mpr ⟨hec,A,hA,her.trans hs⟩)
  apply card_le_card
  intro A hA
  have hle := (card_le_card (ha A hA)).trans ht
  rw [card_powersetCard] at hle
  have h3 : A.card = 3 := by
    have := hl A hA
    by_contra hn
    exact (show ¬ Nat.choose 4 3 ≤ 2 by decide) ((Nat.choose_le_choose _ (by omega)).trans hle)
  exact ha A hA (mem_powersetCard.mpr ⟨Subset.rfl,h3⟩)

namespace FanOrder

theorem proj_rows (h : FanOrder F t x y z w W) :
    usedPoints (project y (twins t x F)) ⊆ insert z (insert w W) := by
  intro j hj
  rw [project_support] at hj
  obtain ⟨hjy,hj⟩ := mem_erase.mp hj
  obtain ⟨R,hr,hjR⟩ := mem_used.mp hj
  obtain ⟨ht,hx,hR,_⟩ := twins_lift h.fan.fails.ac hr
  by_cases hjz : j = z
  · exact mem_insert.mpr (Or.inl hjz)
  by_cases hjw : j = w
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hjw))
  have hjt : j ≠ t := fun e => ht (e ▸ hjR)
  have hjx : j ≠ x := fun e => hx (e ▸ hjR)
  exact mem_insert_of_mem (mem_insert_of_mem (h.fan.in_ordinary.mpr
    ⟨in_used hR (mem_insert_of_mem hjR),by simp [hjt,hjx,hjy],by simp [hjz,hjw]⟩))

theorem support_base (h : FanOrder F t x y z w W) :
    usedPoints (cut z w (project y (twins t x F))) ⊆ W := by
  rw [cut,project_support,project_support]
  intro j hj
  obtain ⟨hjw,hj⟩ := mem_erase.mp hj
  obtain ⟨hjz,hj⟩ := mem_erase.mp hj
  exact (mem_insert.mp ((mem_insert.mp (h.proj_rows hj)).resolve_left hjz)).resolve_left hjw

theorem base_sub (h : FanOrder F t x y z w W) :
    baseEdges (twins t x F) y z w ⊆ petalGraph F t W := by
  intro E he
  obtain ⟨_,A,ha,hs⟩ := mem_shadow.mp he
  have hsub : twins t x F ⊆ F.memberSubfamily t := by
    intro B hb
    obtain ⟨ht,_,hB,_⟩ := twins_lift h.fan.fails.ac hb
    exact mem_memberSubfamily.mpr ⟨hB,ht⟩
  exact mem_filter.mpr ⟨shadow_mono hsub (base_below _ y z w he),
    hs.trans ((in_used ha).trans h.support_base)⟩

theorem reach_sub (h : FanOrder F t x y z w W) :
    reach (twins t x F) y z w ⊆ contacts F t z W := by
  intro i hi
  obtain ⟨hiw,hiP⟩ := mem_erase.mp hi
  have hiz := (mem_nbr.mp hiP).1
  have hiW := (mem_insert.mp ((mem_insert.mp (h.proj_rows (mem_filter.mp hiP).1)).resolve_left
    hiz)).resolve_left hiw
  obtain ⟨_,R,hr,hzR,hiR⟩ := mem_nbr.mp (nbr_project.mp hiP).1
  have hF := (twins_lift h.fan.fails.ac hr).2.2.1
  exact mem_inter.mpr ⟨hiW,mem_thirds.mpr ⟨(h.outside hiW).2.1,hiz,
    _,hF,mem_insert_self _ _,mem_insert_of_mem hzR,mem_insert_of_mem hiR⟩⟩

theorem plain_in_W (h : FanOrder F t x y z w W) :
    usedPoints (neither (offRows (twins t x F) y) z w) ⊆ W := by
  intro i hi
  obtain ⟨R,hr,hiR⟩ := mem_used.mp hi
  obtain ⟨hr',hw⟩ := mem_nonMemberSubfamily.mp hr
  obtain ⟨hG,hz⟩ := mem_nonMemberSubfamily.mp hr'
  have hh := h.proj_rows (in_used (omit_project _ _ hG) hiR)
  exact (mem_insert.mp ((mem_insert.mp hh).resolve_left (fun e => hz (e ▸ hiR)))).resolve_left
    (fun e => hw (e ▸ hiR))

theorem joint_support (h : FanOrder F t x y z w W) :
    usedPoints (pointPair (offRows (twins t x F) y) z w) ⊆ W ∩ thirds F z w := by
  intro i hi
  obtain ⟨R,hr,hiR⟩ := mem_used.mp hi
  obtain ⟨hG,hz,hw⟩ := (pair_mem h.zw).mp hr
  have hi' : i ∈ insert z (insert w R) := mem_insert_of_mem (mem_insert_of_mem hiR)
  have hh := h.proj_rows (in_used (omit_project _ _ hG) hi')
  have hiz : i ≠ z := fun e => hz (e ▸ hiR)
  have hiw : i ≠ w := fun e => hw (e ▸ hiR)
  have hiW := (mem_insert.mp ((mem_insert.mp hh).resolve_left hiz)).resolve_left hiw
  have hF := (twins_lift h.fan.fails.ac (omit_sub _ _ hG)).2.2.1
  exact mem_inter.mpr ⟨hiW,mem_thirds.mpr ⟨hiz,hiw,_,hF,by simp,by simp,mem_insert_of_mem hi'⟩⟩

variable [Fintype α]

theorem ordinary_count (h : FanOrder F t x y z w W) (he : z ∈ nbr t F) :
    (neither (offRows (twins t x F) y) z w).card ≤
      (triplesIn (petalGraph F t W) W).card := by
  have hl := ((h.star.large.subfamily (omit_sub _ y)).subfamily (omit_sub _ z)).subfamily
    (omit_sub _ w)
  exact small_triangles hl h.plain_in_W ((neither_base _ y z w).trans h.base_sub)
    (h.triangle_bound he)

theorem apex_count (h : FanOrder F t x y z w W) :
    ((twins t x F).memberSubfamily y).card ≤ (baseEdges (twins t x F) y z w).card :=
  h.star.link_bound.trans (card_le_card
    (h.star.base_contains h.z_out.2.2.2.2 h.flip.z_out.2.2.2.2))

theorem solo_cost (h : FanOrder F t x y z w W) :
    (solo (offRows (twins t x F) y) z w).card ≤
      (within (petalGraph F t W) (reach (twins t x F) y z w)).card := by
  let D := twins t x F
  let G := offRows D y
  have ha := h.star.ac.subfamily (omit_sub D y)
  have hs := (solo_support D y z w).trans (h.reach_sub.trans inter_subset_left)
  have hle := five_pairs ((link_ac ha z).subfamily (omit_sub _ w))
    (solo_large (h.star.large.subfamily (omit_sub _ y)) z w)
    ((card_le_card hs).trans h.fan.five.le)
  refine hle.trans (card_le_card ?_)
  intro e he
  obtain ⟨_,A,hA,hsub⟩ := mem_shadow.mp he
  exact mem_filter.mpr ⟨h.base_sub (solo_base D y z w he),
    hsub.trans ((in_used hA).trans (solo_support D y z w))⟩

end FanOrder
end VCShadow.Sections
#print axioms VCShadow.Sections.FanOrder.ordinary_count
#print axioms VCShadow.Sections.FanOrder.solo_cost
