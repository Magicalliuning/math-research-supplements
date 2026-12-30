import FanTrace
import GraphBound

/-! Ordinary edges at a core point and the associated exceptional neighborhoods. -/
namespace VCShadow.Sections
open Finset FiveGraph
variable {α : Type*} [DecidableEq α] {F D : Finset (Finset α)}
    {t x y z w i j : α} {W : Finset α}

def petalGraph (F : Finset (Finset α)) (t : α) (W : Finset α) :=
  within (shadow 2 (F.memberSubfamily t)) W

noncomputable def contacts (F : Finset (Finset α)) (t z : α) (W : Finset α) :=
  W ∩ thirds F t z

structure FanOrder (F : Finset (Finset α)) (t x y z w : α) (W : Finset α) : Prop where
  fan : TenFan F {t,x,y} {z,w} W
  tx : t ≠ x
  ty : t ≠ y
  xy : x ≠ y
  zw : z ≠ w

theorem TenFan.order {T Z : Finset α} (h : TenFan F T Z W) (ht : t ∈ T) (hz : z ∈ Z) :
    ∃ x y w, FanOrder F t x y z w W := by
  have hT := (mem_shadow.mp h.core).1
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (show (T.erase t).card = 2 by
    have := card_erase_add_one ht;omega)
  obtain ⟨w,hz'⟩ := card_eq_one.mp (show (Z.erase z).card = 1 by
    have := h.two;have := card_erase_add_one hz;omega)
  have htx : t ≠ x := Ne.symm (mem_erase.mp (show x ∈ T.erase t by rw [he];simp)).1
  have hty : t ≠ y := Ne.symm (mem_erase.mp (show y ∈ T.erase t by rw [he];simp)).1
  have hzw : z ≠ w := Ne.symm (mem_erase.mp (show w ∈ Z.erase z by rw [hz'];simp)).1
  have h1 : T = {t,x,y} := by rw [← insert_erase ht,he]
  have h2 : Z = {z,w} := by rw [← insert_erase hz,hz']
  exact ⟨x,y,w,by rwa [h1,h2] at h,htx,hty,hxy,hzw⟩

theorem in_petalGraph :
    ({i,j} : Finset α) ∈ petalGraph F t W ↔
    i ∈ W ∧ j ∈ W ∧ j ∈ nbr i (F.memberSubfamily t) := by
  simp only [petalGraph,within,mem_filter,insert_subset_iff,singleton_subset_iff,← pair_iff]
  tauto

theorem petal_degree (F : Finset (Finset α)) (t : α) (hi : i ∈ W) :
    degree (petalGraph F t W) i = (W ∩ nbr i (F.memberSubfamily t)).card := by
  let L := W ∩ nbr i (F.memberSubfamily t)
  have he : (petalGraph F t W).filter (fun e => i ∈ e) =
      L.image (fun j => ({i,j} : Finset α)) := by
    ext E
    constructor
    · intro h
      obtain ⟨ha,hiE⟩ := mem_filter.mp h
      have hc := (mem_shadow.mp (mem_filter.mp ha).1).1
      obtain ⟨j,hj⟩ := card_eq_one.mp (show (E.erase i).card = 1 by
        have := card_erase_add_one hiE;omega)
      have hh : E = {i,j} := by rw [← insert_erase hiE,hj]
      rw [hh,in_petalGraph] at ha
      exact mem_image.mpr ⟨j,mem_inter.mpr ha.2,hh.symm⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨in_petalGraph.mpr ⟨hi,mem_inter.mp hj⟩,mem_insert_self _ _⟩
  rw [degree,he]
  exact card_image_of_injOn (fun _ ha _ _ hh =>
    same_edge (mem_nbr.mp (mem_inter.mp ha).2).1 hh)

namespace FanOrder

theorem exchange (h : FanOrder F t x y z w W) : TwoHole F t x :=
  h.fan.two_hole (by simp) (by simp) h.tx

theorem flip (h : FanOrder F t x y z w W) : FanOrder F t x y w z W :=
  ⟨by rw [Finset.pair_comm w z];exact h.fan,h.tx,h.ty,h.xy,h.zw.symm⟩

theorem switch (h : FanOrder F t x y z w W) : FanOrder F t y x z w W :=
  ⟨by rw [Finset.pair_comm y x];exact h.fan,h.ty,h.tx,h.xy.symm,h.zw⟩

theorem reverse (h : FanOrder F t x y z w W) : FanOrder F x t y z w W :=
  ⟨by rw [insert_comm x t];exact h.fan,h.tx.symm,h.xy,h.ty,h.zw⟩

theorem ten (h : FanOrder F t x y z w W) : (usedPoints F).card = 10 := by
  have h1 := h.fan.five
  rw [h.fan.ordinary,card_sdiff_of_subset (union_subset h.fan.inside h.fan.holes),
    card_union_of_disjoint h.fan.disj,(mem_shadow.mp h.fan.core).1,h.fan.two] at h1
  omega

theorem outside (h : FanOrder F t x y z w W) (hi : i ∈ W) :
    i ∈ usedPoints F ∧ i ≠ t ∧ i ≠ x ∧ i ≠ y ∧ i ≠ z ∧ i ≠ w := by
  have h1 := h.fan.in_ordinary.mp hi
  simp only [mem_insert,mem_singleton,not_or] at h1
  exact ⟨h1.1,h1.2.1.1,h1.2.1.2.1,h1.2.1.2.2,h1.2.2⟩

theorem z_out (h : FanOrder F t x y z w W) :
    z ∈ usedPoints F ∧ z ≠ t ∧ z ≠ x ∧ z ≠ y ∧ z ∉ W := by
  have hz : z ∈ ({z,w} : Finset α) := mem_insert_self _ _
  have hn : z ∉ ({t,x,y} : Finset α) := fun hh => disjoint_left.mp h.fan.disj hh hz
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨h.fan.holes hz,hn.1,hn.2.1,hn.2.2,fun hh => (h.fan.in_ordinary.mp hh).2.2 hz⟩

theorem through (h : FanOrder F t x y z w W) : t ∈ usedPoints F :=
  h.fan.inside (mem_insert_self _ _)

theorem cost_sub (h : FanOrder F t x y z w W) :
    shadow 2 ((twins t x F).memberSubfamily y) ⊆ petalGraph F t W := by
  intro E hE
  obtain ⟨hc,A,ha,hEA⟩ := mem_shadow.mp hE
  obtain ⟨hd,hny⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hnt,hnx,hF,_⟩ := twins_lift h.fan.fails.ac hd
  refine mem_filter.mpr ⟨mem_shadow.mpr ⟨hc,insert y A,mem_memberSubfamily.mpr ⟨hF,hnt⟩,
    hEA.trans (subset_insert _ _)⟩,?_⟩
  intro i hi
  have hiA := hEA hi
  have hi' : i ∈ insert y A := mem_insert_of_mem hiA
  have hiF : i ∈ insert t (insert y A) := mem_insert_of_mem hi'
  have hni : i ∉ ({t,x,y} : Finset α) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => hnt (e ▸ hi'),fun e => hnx (e ▸ hi'),fun e => hny (e ▸ hiA)⟩
  exact h.fan.in_ordinary.mpr ⟨in_used hF hiF,hni,fun hz =>
    h.fan.excludes (x := t) (y := y) (by simp) (by simp) h.ty hz
      ⟨_,hF,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),hiF⟩⟩

variable [Fintype α]

theorem cap (h : FanOrder F t x y z w W) (hi : i ∈ usedPoints F) (hj : j ∈ usedPoints F)
    (hn : i ≠ j) : (thirds F i j).card ≤ 6 := by
  have := thirds_card hi hj hn
  have := h.ten
  have := tight_all_pairs_miss_two h.fan.tight h.fan.fails hi hj hn
  omega

theorem star (h : FanOrder F t x y z w W) : FiveSpokes (twins t x F) y W :=
  h.fan.spokes rfl h.tx h.ty h.xy

theorem edges (h : FanOrder F t x y z w W) : 5 ≤ (petalGraph F t W).card :=
  h.star.on_count.trans (h.star.link_bound.trans (card_le_card h.cost_sub))

theorem positive (h : FanOrder F t x y z w W) (hi : i ∈ W) :
    1 ≤ degree (petalGraph F t W) i := by
  obtain ⟨A,ha,hiA⟩ := mem_used.mp
    (show i ∈ usedPoints ((twins t x F).memberSubfamily y) by rw [h.star.link_support]; exact hi)
  obtain ⟨S,hS,hs,hc⟩ := exists_subsuperset_card_eq (n := 2)
    (singleton_subset_iff.mpr hiA) (by simp) (link_min h.star.large y A ha)
  exact card_pos.mpr ⟨S,mem_filter.mpr
    ⟨h.cost_sub (mem_shadow.mpr ⟨hc,A,ha,hs⟩),singleton_subset_iff.mp hS⟩⟩

end FanOrder
end VCShadow.Sections
#print axioms VCShadow.Sections.FanOrder.edges
