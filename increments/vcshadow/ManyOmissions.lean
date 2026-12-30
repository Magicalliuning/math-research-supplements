import FewLargeThree

/-!
# Counting independent rows on a set of jointly realized omissions

A (d+1)-row is kept if at most one of its d-faces has no bottom witness.
All discarded rows are unions of pairs of unwitnessed faces.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F M : Finset (Finset α)}
  {d : ℕ} {Q X Y : Finset α}

def unmapped (d : ℕ) (F : Finset (Finset α)) := shadow d F \ shadow d (bottom d F)

def pairUnions (M : Finset (Finset α)) :=
  (M.powersetCard 2).image (fun D => D.biUnion id)

def keepRows (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) :=
  Q.powersetCard (d+1) \ pairUnions (unmapped d F)

theorem two_missing {i j : α} (hi : i ∈ Y) (_hj : j ∈ Y) (hne : i ≠ j)
    (h1 : Y.erase i ∈ M) (h2 : Y.erase j ∈ M) : Y ∈ pairUnions M := by
  have hij : Y.erase i ≠ Y.erase j := by
    intro he
    exact notMem_erase i Y (he.symm ▸ mem_erase.mpr ⟨hne,hi⟩)
  refine mem_image.mpr ⟨{Y.erase i,Y.erase j},mem_powersetCard.mpr
    ⟨insert_subset_iff.mpr ⟨h1,singleton_subset_iff.mpr h2⟩,by simp [hij]⟩,?_⟩
  ext z
  simp only [mem_biUnion,mem_insert,mem_singleton,id_eq]
  constructor
  · rintro ⟨R,rfl | rfl,h⟩ <;> exact (mem_erase.mp h).2
  · intro h
    by_cases hz : z = i
    · exact ⟨_,Or.inr rfl,mem_erase.mpr ⟨hz ▸ hne,h⟩⟩
    · exact ⟨_,Or.inl rfl,mem_erase.mpr ⟨hz,h⟩⟩

theorem FrameOn.bottom_out (h : FrameOn (larger d F) Q) (hq : d+1 < Q.card)
    (hac : IsAC F) (hc : X ∈ bottom d F) : ¬ X ⊆ Q := by
  intro hs
  obtain ⟨hf,hxc⟩ := mem_filter.mp hc
  obtain ⟨B,hb,hxb⟩ := h.inside hs (by omega)
  rw [hac _ hf _ (mem_filter.mp hb).1 hxb] at hxc
  exact (mem_filter.mp hb).2.ne hxc.symm

theorem FrameOn.keep_recorded (h : FrameOn (larger d F) Q) (hq : d+1 < Q.card)
    (hac : IsAC F) (hx : X ∈ keepRows d F Q) (hy : Y ∈ keepRows d F Q) :
    Recorded F X Y := by
  obtain ⟨hxq,hxc⟩ := mem_powersetCard.mp (mem_sdiff.mp hx).1
  obtain ⟨hyq,hyc⟩ := mem_powersetCard.mp (mem_sdiff.mp hy).1
  by_cases hxy : X = Y
  · subst Y
    obtain ⟨B,hb,hs⟩ := h.inside hxq (by omega)
    exact ⟨B,(mem_filter.mp hb).1,(inter_eq_left.mpr hs).trans (inter_self _).symm⟩
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ X from fun hs =>
    hxy (eq_of_subset_of_card_le hs (by omega)).symm)
  obtain ⟨hiy,hix⟩ := mem_sdiff.mp hi
  have htrace (j : α) (hj : j ∈ Y \ X)
      (hmiss : Y.erase j ∉ unmapped d F) : Recorded F X Y := by
    obtain ⟨hjy,hjx⟩ := mem_sdiff.mp hj
    have hc : (Y.erase j).card = d := by rw [card_erase_of_mem hjy,hyc];omega
    obtain ⟨B,hb,hs⟩ := h.inside hyq (by omega)
    have hm : Y.erase j ∈ shadow d F :=
      mem_shadow.mpr ⟨hc,B,(mem_filter.mp hb).1,(erase_subset _ _).trans hs⟩
    have hbot : Y.erase j ∈ shadow d (bottom d F) :=
      by_contradiction fun hh => hmiss (mem_sdiff.mpr ⟨hm,hh⟩)
    obtain ⟨_,A,ha,hta⟩ := mem_shadow.mp hbot
    have hn := h.bottom_out hq hac ha
    have hlt := card_lt_card (show Q ∩ A ⊂ A from
      ⟨inter_subset_right,fun he => hn (he.trans inter_subset_left)⟩)
    have haC := (mem_filter.mp ha).2
    have he := eq_of_subset_of_card_le (subset_inter ((erase_subset _ _).trans hyq) hta)
      (by omega)
    have hrec : Recorded F Q (Y.erase j) :=
      ⟨A,(mem_filter.mp ha).1,he.symm.trans
        (inter_eq_right.mpr ((erase_subset _ _).trans hyq)).symm⟩
    obtain ⟨C,hC,hce⟩ := hrec.restrict hxq
    refine ⟨C,hC,hce.trans ?_⟩
    ext z
    by_cases hz : z = j
    · subst z; simp [hjx]
    · simp [hz]
  by_cases hn : Y.erase i ∈ unmapped d F
  · by_cases hn' : ∃ j ∈ Y \ X, i ≠ j
    · obtain ⟨j,hj,hij⟩ := hn'
      exact htrace j hj (fun hbad => (mem_sdiff.mp hy).2
        (two_missing hiy (mem_sdiff.mp hj).1 hij hn hbad))
    have heq : Y \ X = {i} := by
      ext j
      exact ⟨fun hh => mem_singleton.mpr
        (by_contradiction fun hne => hn' ⟨j,hh,Ne.symm hne⟩),
        fun hh => (mem_singleton.mp hh).symm ▸ hi⟩
    have h1 := card_sdiff_add_card_inter Y X
    have h2 := card_sdiff_add_card_inter X Y
    rw [heq,card_singleton,inter_comm] at h1
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (X \ Y).card = 1 by omega)
    obtain ⟨hzx,hzy⟩ := mem_sdiff.mp (show z ∈ X \ Y by rw [hz]; simp)
    obtain ⟨B,hb,hzb,hsub,_⟩ := h z (hxq hzx)
    refine ⟨B,(mem_filter.mp hb).1,Subset.antisymm ?_ ?_⟩
    · intro a ha
      obtain ⟨hax,hab⟩ := mem_inter.mp ha
      refine mem_inter.mpr ⟨hax,?_⟩
      by_contra hny
      have haz := mem_singleton.mp (show a ∈ ({z} : Finset α) from
        hz ▸ mem_sdiff.mpr ⟨hax,hny⟩)
      exact hzb (haz ▸ hab)
    · exact inter_subset_inter Subset.rfl ((subset_erase.mpr ⟨hyq,hzy⟩).trans hsub)
  · exact htrace i hi hn

end VCShadow
