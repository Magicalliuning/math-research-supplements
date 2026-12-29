import LinearHoles

/-! When a pair misses exactly one third point, projection can lose at
most one more row than the shadow if a swap survives. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {Q : Finset α} {F : Finset (Finset α)}
  {x y z : α}

theorem MissingBase.cone (h : MissingBase F Q x y z) (hq : 8 ≤ Q.card) :
    ConeTwo (twins x y (shadow 3 F)) (away Q x y z) z := by
  refine ⟨fun hz => (mem_away.mp hz).2.2.2 rfl,?_,?_,fun _ ha => h.spoke ha,fun _ ha => h.two ha⟩
  · unfold away
    have hsub : ({x,y,z} : Finset α) ⊆ Q := insert_subset_iff.mpr
      ⟨h.hx,insert_subset_iff.mpr ⟨h.hy,singleton_subset_iff.mpr h.hz⟩⟩
    rw [card_sdiff_of_subset hsub]
    have hle : ({x,y,z} : Finset α).card ≤ 3 := (card_insert_le _ _).trans
      (Nat.add_le_add_right card_le_two 1)
    omega
  · intro E he i hi
    obtain ⟨hx,hy,hx',_⟩ := twins_lift (shadow_ac _ _) he
    obtain ⟨_,A,ha,hs⟩ := mem_shadow.mp hx'
    by_cases hn : i = z
    · exact mem_insert.mpr (Or.inl hn)
    exact mem_insert_of_mem (mem_away.mpr ⟨h.supp _ ha (hs (mem_insert_of_mem hi)),
      fun e => hx (e ▸ hi),fun e => hy (e ▸ hi),hn⟩)

theorem MissingBase.allow (h : MissingBase F Q x y z) :
    (allowance 3 F x y).card ≤ 2 := by
  have hs : allowance 3 F x y ⊆ ({∅,{z}} : Finset (Finset α)) := by
    intro T ht
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
    obtain ⟨hc,A,ha,hsa⟩ := low_iff.mp ht'
    rcases T.eq_empty_or_nonempty with he | hne
    · exact mem_insert.mpr (Or.inl he)
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have hh := singleton_subset_iff.mp hsa
    simp only [mem_erase] at hh
    obtain ⟨hiy,hix,hib⟩ := hh
    have hi : Hole F x y i := by
      rintro ⟨C,hC,hxc,hyc,hic⟩
      have hnx : x ∉ ({y,i} : Finset α) := by simp [h.hxy,hix.symm]
      apply hn
      exact in_cut.mpr ⟨{x,y,i},mem_shadow.mpr
        ⟨by rw [card_insert_of_notMem hnx,card_pair hiy.symm],C,hC,insert_subset_iff.mpr
          ⟨hxc,insert_subset_iff.mpr ⟨hyc,singleton_subset_iff.mpr hic⟩⟩⟩,
        by rw [erase_insert hnx,erase_insert (show y ∉ ({i} : Finset α) by simp [hiy.symm])]⟩
    have he := h.unique x h.hx y h.hy h.hxy i (h.supp _ hb hib) hix hiy hi z h.hz h.hzx h.hzy h.hole
    rw [he]
    exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hs).trans card_le_two

theorem MissingBase.strict [Fintype α] (h : MissingBase F Q x y z) (hq : 8 ≤ Q.card)
    (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 3 F) :
    F.card < (shadow 3 F).card := by
  have hcone := h.cone hq
  have hgap := hcone.gap (twins_ac hac x y) (double_vc (project_vc hv x) y)
    (twins_rank (k := 2) hac hl x y) (shadow_twins hac x y)
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have h3 := h.allow
  change (twins x y F).card + 2 ≤ (twins x y (shadow 3 F)).card at hgap
  rcases (twins x y F).eq_empty_or_nonempty with he | hn
  · have h4 := cut_allowance (by decide) hac hv hl x y
    have h5 := hcone.count
    rw [he,card_empty] at h1
    omega
  · have h4 := strict_allowance (by decide) hac hv hl hn
    omega

end VCShadow.Sections
#print axioms VCShadow.Sections.MissingBase.strict
