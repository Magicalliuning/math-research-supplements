import CutAllowance

/-!
# A full-codegree pair in a residual family at d = 3

Both endpoints occur with every third point. The exchange family of
the shadow is a graph of minimum degree at least two. The corresponding
double section is a VC-two antichain falling short by exactly one.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z : α} {A S : Finset α}

def rest (x y : α) (F : Finset (Finset α)) := ((usedPoints F).erase x).erase y

theorem edge_after (hxy : x ≠ y) (ha : A ∈ F)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y)
    {w : α} (hw : w ∈ A) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    ({z,w} : Finset α) ∈ twins x y (shadow 3 F) := by
  exact shadow_twins_inside hxy ha hx hy (insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr hw⟩)
    (card_pair hwz.symm) (by simp [hzx.symm,hwx.symm]) (by simp [hzy.symm,hwy.symm])

theorem two_neighbors (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hp : ThroughPair F x y) (hz : z ∈ rest x y F) :
    ∃ S ∈ twins x y (shadow 3 F), ∃ T ∈ twins x y (shadow 3 F),
      S ≠ T ∧ z ∈ S ∧ z ∈ T := by
  obtain ⟨hzy,hh⟩ := mem_erase.mp hz
  obtain ⟨hzx,hzu⟩ := mem_erase.mp hh
  have hxy := (mem_nbr.mp hp.1).1.symm
  obtain ⟨A,ha,hx,hy,hzA⟩ := hp.2 z hzu hzx hzy
  have hm : ({x,y,z} : Finset α) ∈ shadow 3 (F.erase A) := by
    rw [ht.erase_shadow (by decide) hl ha]
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem
      (show x ∉ ({y,z} : Finset α) by simp [hxy,hzx.symm]),card_pair hzy.symm],
      A,ha,insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hzA⟩⟩⟩
  obtain ⟨_,B,hb,hsub⟩ := mem_shadow.mp hm
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  simp only [insert_subset_iff,singleton_subset_iff] at hsub
  obtain ⟨hxb,hyb,hzb⟩ := hsub
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
    fun h => hne (hac A ha B hb' h).symm)
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun h => hne (hac B hb' A ha h))
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hiz : i ≠ z := fun e => hib (e.symm ▸ hzb)
  have hjz : j ≠ z := fun e => hja (e.symm ▸ hzA)
  have h1 := edge_after hxy ha hx hy hzA hzx hzy hia
    (fun e => hib (e.symm ▸ hxb)) (fun e => hib (e.symm ▸ hyb)) hiz
  have h2 := edge_after hxy hb' hxb hyb hzb hzx hzy hjb
    (fun e => hja (e.symm ▸ hx)) (fun e => hja (e.symm ▸ hy)) hjz
  refine ⟨_,h1,_,h2,?_,mem_insert_self _ _,mem_insert_self _ _⟩
  intro he
  have hin : i ∈ ({z,j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  exact hib ((mem_singleton.mp ((mem_insert.mp hin).resolve_left hiz)).symm ▸ hjb)

theorem through_hub (hp : ThroughPair F x y)
    (hall : (rest x y F).powersetCard 2 ⊆ twins x y (shadow 3 F)) :
    TripleHub F (usedPoints F) x := by
  obtain ⟨hy,A,ha,hx,_⟩ := mem_nbr.mp hp.1
  refine ⟨in_used ha hx,fun _ hb => in_used hb,?_⟩
  intro S hs hc hxs
  by_cases hys : y ∈ S
  · have hcard : (S \ {x,y}).card = 1 := by
      rw [card_sdiff_of_subset (insert_subset_iff.mpr
        ⟨hxs,singleton_subset_iff.mpr hys⟩),card_pair hy.symm,hc]
    obtain ⟨z,hz⟩ := card_eq_one.mp hcard
    obtain ⟨hzs,hzn⟩ := mem_sdiff.mp (show z ∈ S \ {x,y} by rw [hz];simp)
    simp only [mem_insert,mem_singleton,not_or] at hzn
    obtain ⟨B,hb,hxb,hyb,hzb⟩ := hp.2 z (hs hzs) hzn.1 hzn.2
    refine mem_shadow.mpr ⟨hc,B,hb,?_⟩
    intro i hi
    by_cases h : i ∈ ({x,y} : Finset α)
    · exact (insert_subset_iff.mpr ⟨hxb,singleton_subset_iff.mpr hyb⟩ :
        ({x,y} : Finset α) ⊆ B) h
    · have he := mem_singleton.mp (show i ∈ ({z} : Finset α) from hz ▸ mem_sdiff.mpr ⟨hi,h⟩)
      exact he.symm ▸ hzb
  · have hh : S.erase x ∈ (rest x y F).powersetCard 2 := mem_powersetCard.mpr
      ⟨subset_erase.mpr ⟨erase_subset_erase _ hs,fun h => hys (mem_erase.mp h).2⟩,
        by rw [card_erase_of_mem hxs,hc]⟩
    have h := (twins_lift (shadow_ac _ _) (hall hh)).2.2.1
    rwa [insert_erase hxs] at h

end VCShadow.Sections
