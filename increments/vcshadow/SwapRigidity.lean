import SwapClosure

/-!
# Rigidity of exact swaps

The conclusion uses the support of one co-occurring pair and allows all
other ambient points to be unused.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {x y z w : α}

theorem ExactAll.layer_at (h : ExactAll k F) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (hy : y ∈ nbr x F) :
    ∃ s : ℕ, k < s ∧ (pairSupport F x y).card = s+k+2 ∧
      twins x y F = (((pairSupport F x y).erase x).erase y).powersetCard s := by
  obtain ⟨s,Q,hs,hq,he⟩ := (h x y hy).full
  have hQ : Q = usedPoints (twins x y F) := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq (n := s) (singleton_subset_iff.mpr hi)
        (by rw [card_singleton]; omega) (by omega)
      exact mem_used.mpr ⟨A,he.symm ▸ mem_powersetCard.mpr ⟨hAQ,hAc⟩,
        singleton_subset_iff.mp hA⟩
    · intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      rw [he] at ha
      exact (mem_powersetCard.mp ha).1 hiA
  have hsup : ((pairSupport F x y).erase x).erase y = Q := by
    rw [hQ]
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨hiy,hh⟩ := mem_erase.mp hi
      obtain ⟨hix,hm⟩ := mem_erase.mp hh
      exact (h x y hy).in_support hk hl hm hix hiy
    · intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      obtain ⟨hx',hy',_,_⟩ := twins_lift hac ha
      exact mem_erase.mpr ⟨fun h => hy' (h ▸ hiA),mem_erase.mpr
        ⟨fun h => hx' (h ▸ hiA),h.back hk hac hl hy hi⟩⟩
  obtain ⟨hn,B,hb,hxb,hyb⟩ := mem_nbr.mp hy
  have hx' : x ∈ pairSupport F x y := in_pair.mpr ⟨B,hb,hxb,hyb,hxb⟩
  have hy' : y ∈ (pairSupport F x y).erase x :=
    mem_erase.mpr ⟨hn,in_pair.mpr ⟨B,hb,hxb,hyb,hyb⟩⟩
  have h1 := card_erase_add_one hx'
  have h2 := card_erase_add_one hy'
  rw [hsup] at h2
  exact ⟨s,hs,by omega,by rw [hsup,he]⟩


theorem ExactAll.layer (h : ExactAll k F) (hk : 1 ≤ k)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) : Layer (k+1) F := by
  obtain ⟨A,ha⟩ := hne
  have hca := hl _ ha
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨hn,hya⟩ := mem_erase.mp hy
  have hedge : y ∈ nbr x F := mem_nbr.mpr ⟨hn,A,ha,hx,hya⟩
  let Q := pairSupport F x y
  obtain ⟨s,hs,hq,_⟩ := h.layer_at hk hac hl hedge
  change Q.card = s+k+2 at hq
  have hfull : Q.powersetCard (s+1) ⊆ F := by
    intro R hr
    obtain ⟨hrq,hrc⟩ := mem_powersetCard.mp hr
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ R from
      fun hh => by have := card_le_card hh;omega)
    obtain ⟨hwq,hwn⟩ := mem_sdiff.mp hw
    have hwz : w ≠ z := fun he => hwn (he.symm ▸ hz)
    obtain ⟨hedge',heq⟩ := h.move hk hac hl hedge (hrq hz) hwq hwz
    obtain ⟨s',_,hc',he'⟩ := h.layer_at hk hac hl hedge'
    change pairSupport F z w = Q at heq
    rw [heq] at he' hc'
    have ht : R.erase z ∈ twins z w F := by
      rw [he',mem_powersetCard]
      exact ⟨subset_erase.mpr ⟨erase_subset_erase _ hrq,fun hh => hwn (mem_erase.mp hh).2⟩,
        by rw [card_erase_of_mem hz]; omega⟩
    have hr' := (twins_lift hac ht).2.2.1
    rwa [insert_erase hz] at hr'
  exact ⟨s+1,Q,by omega,by omega,eq_of_layer_subset hac hv (by omega) (by omega) hfull⟩

theorem layer_of_all_cuts (hk : 1 ≤ k) (h : SolvesAt α k) (hac : IsAC F)
    (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (ht : Tight (k+1) F)
    (hp : ∀ x y, y ∈ nbr x F → (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card) :
    Layer (k+1) F := by
  have he : ExactAll k F := fun x y hy => exactSwap_of_cut hk h hac hv hl ht hy (hp x y hy)
  exact he.layer hk ht.nonempty hac hv hl

end VCShadow.Sections
#print axioms VCShadow.Sections.ExactAll.layer
#print axioms VCShadow.Sections.layer_of_all_cuts
