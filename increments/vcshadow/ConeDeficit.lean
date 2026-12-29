import TwoMissing

/-! A conditional two-unit cost for exchange families with two missing neighbors. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {D K : Finset (Finset α)}
    {U : Finset α} {z : α}

structure ConeTwo (K : Finset (Finset α)) (U : Finset α) (z : α) : Prop where
  outside : z ∉ U
  many : 5 ≤ U.card
  supp : ∀ E ∈ K, E ⊆ insert z U
  spokes : ∀ a ∈ U, ({z,a} : Finset α) ∈ K
  two : ∀ a ∈ U, (U.filter fun w => w ≠ a ∧ ({a,w} : Finset α) ∉ K).card = 2

theorem ConeTwo.count (h : ConeTwo K U z) : 5 ≤ K.card := by
  let f := fun a => ({z,a} : Finset α)
  have hi : Set.InjOn f U := by
    intro a ha b _ he
    have hn : a ≠ z := fun e => h.outside (e ▸ ha)
    have hm : a ∈ f b := he ▸ (show a ∈ f a from mem_insert_of_mem (mem_singleton_self _))
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hn)
  have hs : U.image f ⊆ K := by
    intro A ha
    obtain ⟨a,hu,rfl⟩ := mem_image.mp ha
    exact h.spokes _ hu
  have hm := card_le_card hs
  rw [card_image_of_injOn hi] at hm
  exact h.many.trans hm

theorem ConeTwo.not_close (h : ConeTwo K U z) {Q : Finset α}
    (hs : Q.powersetCard 2 ⊆ K) (hc : K.card ≤ (Q.powersetCard 2).card + 1) : False := by
  have hone : (K \ Q.powersetCard 2).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hs
    omega
  have hu : (U \ Q).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    have loss (i : α) (hi : i ∈ U \ Q) : ({z,i} : Finset α) ∈ K \ Q.powersetCard 2 :=
      mem_sdiff.mpr ⟨h.spokes i (mem_sdiff.mp hi).1,fun he =>
        (mem_sdiff.mp hi).2 ((mem_powersetCard.mp he).1
          (mem_insert_of_mem (mem_singleton_self _)))⟩
    have he := card_le_one.mp hone _ (loss _ ha) _ (loss _ hb)
    have hm : a ∈ ({z,b} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun e =>
      h.outside (e ▸ (mem_sdiff.mp ha).1))
  have hq : (U ∩ Q).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter U Q
    have := h.many
    omega)
  obtain ⟨a,ha⟩ := hq
  have hsub : U.filter (fun w => w ≠ a ∧ ({a,w} : Finset α) ∉ K) ⊆ U \ Q := by
    intro w hw
    obtain ⟨hwu,hne,hn⟩ := mem_filter.mp hw
    refine mem_sdiff.mpr ⟨hwu,fun hwq => hn (hs (mem_powersetCard.mpr ⟨?_,card_pair hne.symm⟩))⟩
    exact insert_subset_iff.mpr ⟨(mem_inter.mp ha).2,singleton_subset_iff.mpr hwq⟩
  have hle := (card_le_card hsub).trans hu
  rw [h.two a (mem_inter.mp ha).1] at hle
  omega

theorem pair_iff {a b : α} : b ∈ nbr a D ↔ ({a,b} : Finset α) ∈ shadow 2 D := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp h
    simp only [insert_subset_iff,singleton_subset_iff] at hs
    exact mem_nbr.mpr ⟨(card_pair_eq_two_iff.mp hc).symm,_,ha,hs⟩

theorem ConeTwo.gap [Fintype α] (h : ConeTwo K U z) (ha : IsAC D)
    (hv : D.vcDim ≤ 2) (hl : Large 2 D) (hs : shadow 2 D ⊆ K) :
    D.card + 2 ≤ K.card := by
  by_contra! hn
  have hkc := h.count
  have hne : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨hle,hiff⟩ := dimension_two_shadow hne ha hv hl
  have hlt : D.card < (shadow 2 D).card := by
    refine lt_of_le_of_ne hle ?_
    intro he
    obtain ⟨s,Q,hs',hq,hD⟩ := hiff.mp he
    have hsh : shadow 2 D = Q.powersetCard 2 := by
      rw [hD,layer_shadow hs'.le (by omega)]
    rw [hsh] at hs he
    exact h.not_close hs (by omega)
  have he := eq_of_subset_of_card_le hs (by omega)
  have hu : nbr z D = U := by
    ext a
    rw [pair_iff,he]
    constructor
    · intro hm
      have hh := h.supp _ hm (mem_insert_of_mem (mem_singleton_self _))
      have hn' : a ∈ nbr z D := pair_iff.mpr (he.symm ▸ hm)
      exact (mem_insert.mp hh).resolve_left (mem_nbr.mp hn').1
    · exact h.spokes _
  have hz : Universal D z := by
    intro a had hne'
    obtain ⟨A,hA,hxa⟩ := mem_used.mp had
    obtain ⟨T,hsT,hTa,hTc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hxa)
      (n := 2) (by simp) (by have := hl _ hA;omega)
    have hmem := mem_shadow.mpr ⟨hTc,A,hA,hTa⟩
    rw [he] at hmem
    rw [hu]
    exact (mem_insert.mp (h.supp _ hmem (singleton_subset_iff.mp hsT))).resolve_left hne'
  refine no_two_missing ha hv hl (by rw [he];omega) hz (by rw [hu];exact h.many) ?_
  intro a haa
  rw [hu] at haa
  unfold missed
  rw [hu,← h.two a haa]
  congr 1
  ext w
  simp only [mem_sdiff,mem_insert,mem_filter,pair_iff,he,not_or]

end VCShadow.Sections
#print axioms VCShadow.Sections.ConeTwo.gap
