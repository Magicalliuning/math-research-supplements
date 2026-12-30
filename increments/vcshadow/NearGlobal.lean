import NearPropagation

/-!
# The co-occurrence support is global and all joint ranks agree

Only separation two is used for comparing the member size with
that of a neighboring exchange lift.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {k : ℕ} {x y z w : α} {A Q : Finset α}

theorem NearPairs.common_support (h : NearPairs k F) (hy : y ∈ nbr x F) :
    pairSupport F x y = usedPoints F := by
  let W := pairSupport F x y
  have hs : W ⊆ usedPoints F := by
    intro i hi
    obtain ⟨B,hb,_,_,hib⟩ := in_pair.mp hi
    exact in_used hb hib
  refine Subset.antisymm hs ?_
  have hclosed (B : Finset α) (hb : B ∈ F) (hh : 2 ≤ (W ∩ B).card) : B ⊆ W := by
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
    obtain ⟨hiW,hiB⟩ := mem_inter.mp hi
    obtain ⟨hjW,hjB⟩ := mem_inter.mp hj
    have he := (h.move hy hiW hjW hij.symm).2
    exact fun _ hB => he.subset (in_pair.mpr ⟨B,hb,hiB,hjB,hB⟩)
  let G := F.filter (· ⊆ W)
  have hg : G ⊆ F := filter_subset _ _
  have hn : G.Nonempty := by
    obtain ⟨_,B,hb,hxb,hyb⟩ := mem_nbr.mp hy
    exact ⟨B,mem_filter.mpr ⟨hb,fun _ hi => in_pair.mpr ⟨B,hb,hxb,hyb,hi⟩⟩⟩
  have hall : F ⊆ G := by
    by_contra hno
    obtain ⟨T,ht,ht'⟩ := h.cross ⟨hg,hno⟩ hn
    obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
    obtain ⟨_,C,hc',htc⟩ := mem_shadow.mp ht'
    obtain ⟨hcf,hcn⟩ := mem_sdiff.mp hc'
    have hk := h.two
    have := card_le_card (subset_inter (htb.trans (mem_filter.mp hb).2) htc)
    exact hcn (mem_filter.mpr ⟨hcf,hclosed C hcf (by omega)⟩)
  intro i hi
  obtain ⟨B,hb,hB⟩ := mem_used.mp hi
  exact (mem_filter.mp (hall hb)).2 hB

theorem NearPairs.universal (h : NearPairs k F) (hx : x ∈ usedPoints F)
    (hy : y ∈ usedPoints F) (hn : y ≠ x) : y ∈ nbr x F := by
  obtain ⟨B,hb⟩ := h.nonempty
  have hk := h.two
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < B.card by have := h.large B hb;omega)
  have he : j ∈ nbr i F := mem_nbr.mpr ⟨hij.symm,B,hb,hi,hj⟩
  rw [← h.common_support he] at hx hy
  exact (h.move he hx hy hn).1

theorem NearPairs.common_rank (h : NearPairs k F) :
    ∃ s, k < s ∧ (usedPoints F).card = s+k+2 ∧
    ∀ i ∈ usedPoints F, ∀ j ∈ usedPoints F, j ≠ i →
      ∀ S ⊆ ((usedPoints F).erase i).erase j, S.card < s →
        ∃ U ∈ twins i j F, U.card = s ∧ S ⊆ U := by
  obtain ⟨B,hb⟩ := h.nonempty
  have hk := h.two
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < B.card by have := h.large B hb;omega)
  have he : j ∈ nbr i F := mem_nbr.mpr ⟨hij.symm,B,hb,hi,hj⟩
  obtain ⟨s,hs,hq,_⟩ := h.rank_at he
  rw [h.common_support he] at hq
  refine ⟨s,hs,hq,?_⟩
  intro a ha b hb' hba
  have hedge := h.universal ha hb' hba
  obtain ⟨t,_,ht,hfill⟩ := h.rank_at hedge
  rw [h.common_support hedge] at ht hfill
  rwa [show s = t by omega]

theorem NearPairs.shape (h : NearPairs k F) :
    ∃ s, k < s ∧ (usedPoints F).card = s+k+2 ∧
      (∀ A ∈ F, A.card = s+1) ∧ shadow (k+1) F = (usedPoints F).powersetCard (k+1) := by
  obtain ⟨s,hs,hq,hfill⟩ := h.common_rank
  have hk := h.two
  refine ⟨s,hs,hq,?_,?_⟩
  · intro B hb
    have hbc := h.large B hb
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < B.card by omega)
    let V := (B.erase i).erase j
    have hvc : V.card + 2 = B.card := by
      unfold V
      have := card_erase_add_one (show j ∈ B.erase i from mem_erase.mpr ⟨hij.symm,hj⟩)
      have := card_erase_add_one hi
      omega
    obtain ⟨S,hsv,hsc⟩ := exists_subset_card_eq (show min V.card (s-1) ≤ V.card from min_le_left _ _)
    have hu := hsv.trans (erase_subset_erase j (erase_subset_erase i (in_used hb)))
    obtain ⟨T,ht,htc,hst⟩ := hfill i (in_used hb hi) j (in_used hb hj) hij.symm S hu (by omega)
    obtain ⟨hiT,_,hT,_⟩ := twins_lift h.ac ht
    have his : i ∉ S := fun hh => hiT (hst hh)
    have hsb : S ⊆ B := hsv.trans ((erase_subset _ _).trans (erase_subset _ _))
    have hc := card_le_card (subset_inter (insert_subset_iff.mpr ⟨hi,hsb⟩)
      (insert_subset_insert i hst))
    rw [card_insert_of_notMem his] at hc
    have he := equal_close (h.sep.smaller hk) hb hT
      (by rw [card_insert_of_notMem hiT];omega)
    rwa [card_insert_of_notMem hiT,htc] at he
  refine Subset.antisymm ?_ ?_
  · intro S hS
    obtain ⟨hc,A,ha,hsa⟩ := mem_shadow.mp hS
    exact mem_powersetCard.mpr ⟨hsa.trans (in_used ha),hc⟩
  intro S hS
  obtain ⟨hsq,hc⟩ := mem_powersetCard.mp hS
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ usedPoints F ⊆ S from
    fun hh => by have := card_le_card hh;omega)
  obtain ⟨hjq,hjs⟩ := mem_sdiff.mp hj
  have hji : j ≠ i := fun hh => hjs (hh.symm ▸ hi)
  have hs' := subset_erase.mpr ⟨erase_subset_erase i hsq,
    show j ∉ S.erase i from fun hh => hjs (mem_erase.mp hh).2⟩
  obtain ⟨T,ht,_,hsub⟩ := hfill i (hsq hi) j hjq hji _ hs'
    (by rw [card_erase_of_mem hi,hc];omega)
  have hm := (twins_lift h.ac ht).2.2.1
  exact mem_shadow.mpr ⟨hc,_,hm,by simpa only [insert_erase hi] using insert_subset_insert i hsub⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.NearPairs.common_support
#print axioms VCShadow.FieldProof.NearPairs.shape
