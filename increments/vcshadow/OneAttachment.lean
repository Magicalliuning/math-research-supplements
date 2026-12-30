import OrdinaryCost

/-!
# A core point cannot meet just one exceptional point

The two large antichains on five points would need disjoint
shattered pairs inside a graph with at most seven edges.
-/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {A B H F : Finset (Finset α)}
    {W : Finset α} {t x y z w : α}

theorem shat_in_shadow (A : Finset (Finset α)) : shatteredPairs A ⊆ shadow 2 A := by
  intro S hs
  obtain ⟨hsh,hc⟩ := mem_filter.mp hs
  exact mem_shadow.mpr ⟨hc,(mem_shatterer.mp hsh).exists_superset⟩

theorem first_support_of_pairs (ha : Large 1 A) (hs : shadow 2 A ⊆ shadow 2 B) :
    usedPoints A ⊆ usedPoints B := by
  intro i hi
  obtain ⟨R,hr,hiR⟩ := mem_used.mp hi
  obtain ⟨S,hS,hSR,hc⟩ := exists_subsuperset_card_eq (n := 2)
    (singleton_subset_iff.mpr hiR) (by simp) (ha R hr)
  obtain ⟨_,U,hu,hSU⟩ := mem_shadow.mp (hs (mem_shadow.mpr ⟨hc,R,hr,hSR⟩))
  exact in_used hu (hSU (singleton_subset_iff.mp hS))

theorem single_side_impossible [Fintype α]
    (ha : IsAC A) (va : A.vcDim ≤ 2) (la : Large 1 A) (ua : (usedPoints A).card = 5)
    (hb : IsAC B) (vb : B.vcDim ≤ 2) (lb : Large 1 B) (ub : (usedPoints B).card ≤ 5)
    (sA : shadow 2 A ⊆ H) (sB : shadow 2 B ⊆ H)
    (hd : Disjoint (shatteredPairs A) (shatteredPairs B)) (he : H.card ≤ 7)
    (hbal : H.card + (usedPoints B).card + 1 ≤ A.card + B.card) : False := by
  have hA := (five_pairs ha la ua.le).trans (card_le_card sA)
  have hB := (five_pairs hb lb ub).trans (card_le_card sB)
  have h4 := degree_four hb lb (by omega)
  have h5 : A.card ≤ 5 := by
    by_contra! h6
    have h1 := vc2_ac_shat_deficit_le_on ha va (Subset.rfl : usedPoints A ⊆ usedPoints A)
      (by omega) (by omega)
    have h2 := vc2_ac_shat_deficit_le_on hb vb (Subset.rfl : usedPoints B ⊆ usedPoints B)
      (by omega) (by omega)
    have hcnt := card_le_card (union_subset ((shat_in_shadow _).trans sA)
      ((shat_in_shadow _).trans sB))
    rw [card_union_of_disjoint hd] at hcnt
    have := hcnt.trans he
    omega
  have heq := eq_of_subset_of_card_le sB
    ((show H.card ≤ B.card by omega).trans (five_pairs hb lb ub))
  have := card_le_card (first_support_of_pairs la (sA.trans heq.symm.subset))
  omega

theorem member_below (F : Finset (Finset α)) (x : α) : F.memberSubfamily x ⊆ project x F :=
  fun _ h => mem_project.mpr ⟨(mem_memberSubfamily.mp h).2,Or.inr (mem_memberSubfamily.mp h).1⟩

theorem solo_disjoint (hv : F.vcDim ≤ 2) (y z w : α) :
    Disjoint (shatteredPairs (F.memberSubfamily y))
      (shatteredPairs (solo (offRows F y) z w)) := by
  refine disjoint_left.mpr ?_
  intro E h1 h2
  obtain ⟨ha,hc⟩ := mem_filter.mp h1
  have hs := mem_shatterer.mp (mem_filter.mp h2).1
  have hsh := hs.mono_left ((omit_sub _ w).trans (member_below (offRows F y) z))
  exact no_common_trace hv hc (mem_shatterer.mp ha) (project_shat hsh).2

namespace FanOrder

theorem no_solo (h : FanOrder F t x y z w W) (hn : w ∉ nbr t F) :
    solo (offRows (twins t x F) y) w z = ∅ ∧ pointPair (offRows (twins t x F) y) z w = ∅ := by
  let G := offRows (twins t x F) y
  have hnot (R : Finset α) (hr : R ∈ G) : w ∉ R := by
    intro hw
    exact hn (mem_nbr.mpr ⟨h.flip.z_out.2.1,_,
      (twins_lift h.fan.fails.ac (omit_sub _ _ hr)).2.2.1,mem_insert_self _ _,mem_insert_of_mem hw⟩)
  constructor
  · refine eq_empty_of_forall_notMem fun R hr => ?_
    exact hnot _ (mem_memberSubfamily.mp (mem_nonMemberSubfamily.mp hr).1).1 (mem_insert_self _ _)
  refine eq_empty_of_forall_notMem fun R hr => ?_
  exact hnot _ ((pair_mem h.zw).mp hr).1 (mem_insert_of_mem (mem_insert_self _ _))

theorem force_joint [Fintype α] (h : FanOrder F t x y z w W)
    (he : z ∈ nbr t F) : w ∈ thirds F t z := by
  by_contra hn
  obtain ⟨hm,ht,hno⟩ := h.alone_bounds he hn
  let D := twins t x F
  let C := offRows D y
  let L := D.memberSubfamily y
  let R := solo C z w
  let H := baseEdges D y z w
  have hAC : IsAC C := h.star.ac.subfamily (omit_sub D y)
  have hVC : C.vcDim ≤ 2 := subfamily_vc h.star.vc (omit_sub D y)
  have hU : (usedPoints L).card = 5 :=
    (congrArg card h.star.link_support).trans h.fan.five
  have hsub : usedPoints R ⊆ reach D y z w := solo_support _ _ _ _
  have hR : (usedPoints R).card ≤ 5 :=
    (card_le_card (hsub.trans (h.reach_sub.trans inter_subset_left))).trans h.fan.five.le
  have hH : H.card ≤ 7 := (card_le_card h.base_sub).trans hm
  have hbal := h.star.balance h.zw
  obtain ⟨h1,h2⟩ := h.no_solo hno
  have h3 := (h.ordinary_count he).trans ht
  dsimp only at hbal
  rw [h1,h2,card_empty] at hbal
  have h4 := card_le_card hsub
  have hb : H.card + (usedPoints R).card + 1 ≤ L.card + R.card := by
    unfold H L R C D at *
    omega
  exact single_side_impossible (link_ac h.star.ac y)
    (subfamily_vc (project_vc h.star.vc y) (member_below _ _)) (link_min h.star.large y) hU
    ((link_ac hAC z).subfamily (omit_sub _ w))
    (subfamily_vc (project_vc hVC z) ((omit_sub _ w).trans (member_below _ _)))
    (solo_large (h.star.large.subfamily (omit_sub _ y)) z w) hR
    (h.star.base_contains h.z_out.2.2.2.2 h.flip.z_out.2.2.2.2)
    (solo_base D y z w) (solo_disjoint h.star.vc y z w) hH hb

end FanOrder
end VCShadow.Sections
#print axioms VCShadow.Sections.single_side_impossible
#print axioms VCShadow.Sections.FanOrder.force_joint
