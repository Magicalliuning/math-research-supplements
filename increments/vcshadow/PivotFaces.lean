import PivotIncidence

/-!
# A missing trace forces all its normalized weights onto its containing facets

This argument uses two distinct facets at once. It does not divide
by a multiplicity and does not need a weight at the empty face.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d : ℕ} {B U T E : Finset α} {μ : F → K}

structure BlockedTrace (K : Type*) [Field K] (d : ℕ) (F : Finset (Finset α))
    (E B : Finset α) : Prop where
  small : B.card < d
  every : ∀ j ∈ E \ B, ∀ w : α → K, Normalized F B w →
    ∑ i ∈ (E.erase j) \ B, w i = 1

theorem missing_cell_at_facet (hm : Missing d F E B)
    {j : α} (hj : j ∈ E \ B) (hz : moment μ E = 0)
    (hoff : ∀ S, B ⊆ S → S.card ≤ d → j ∈ S → moment μ S = 0) :
    cell μ B (E.erase j \ B) = 0 := by
  obtain ⟨hjE,hjB⟩ := mem_sdiff.mp hj
  have he : insert j B ∪ (E.erase j \ B) = E := by
    rw [insert_union,union_sdiff_of_subset (subset_erase.mpr ⟨hm.sub,hjB⟩),insert_erase hjE]
  have he' : insert j (E.erase j \ B) = E \ B := by
    ext i
    simp only [mem_insert,mem_erase,mem_sdiff]
    grind
  have hi : j ∉ E.erase j \ B := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
  have hh := missing_cell_zero hm μ
  rw [← he',cell_insert,sub_eq_zero] at hh
  rw [hh,cell_formula_between μ _ _ (disjoint_insert_left.mpr ⟨hi,disjoint_sdiff⟩) ?_,he,hz,mul_zero]
  intro S hs _ hc
  rw [he,hm.size] at hc
  exact hoff S ((subset_insert _ _).trans hs) (by omega) (hs (mem_insert_self _ _))

variable [Fintype α]

theorem zero_cell_normalizes (hT : T.card = d) (hB : B ⊆ T)
    (h1 : moment μ T = 1) (hc : cell μ B (T \ B) = 0)
    (hoff : ∀ S, B ⊆ S → S.card ≤ d → ¬ S ⊆ T → moment μ S = 0)
    {w : α → K} (hw : Normalized F B w) : ∑ i ∈ T \ B, w i = 1 := by
  have htop := hw.moment_sum μ hB
  rw [h1,mul_one] at htop
  have hsum := hw.cell_sum μ (Subset.rfl : B ⊆ B) (T \ B)
  rw [hc,mul_zero,union_sdiff_of_subset hB] at hsum
  apply Eq.symm
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (pow_ne_zero (T \ B).card (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
  rw [htop,mul_zero,hsum,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hiT := (mem_sdiff.mp hi).2
  have hin : i ∉ T \ B := fun h => hiT (mem_sdiff.mp h).1
  have hU : insert i B ∪ (T \ B) = insert i T := by rw [insert_union,union_sdiff_of_subset hB]
  rw [cell_formula_between μ _ _ (disjoint_insert_left.mpr ⟨hin,disjoint_sdiff⟩) ?_,hU,
    mul_left_comm]
  intro S hs _ hlt
  rw [hU,card_insert_of_notMem hiT,hT] at hlt
  exact hoff S ((subset_insert _ _).trans hs) (by omega) (fun h => hiT (h (hs (mem_insert_self _ _))))

theorem PositiveSystem.blocks (h : PositiveSystem K d F)
    (ha : IsAC F) (hv : F.vcDim ≤ d) (he : F.card = (shadow d F).card)
    (hef : E ∈ shadow (d+1) F) (hm : Missing d F E B) (hne : B.Nonempty) :
    BlockedTrace K d F E B := by
  obtain ⟨i,hi⟩ := hne
  have hiE := hm.sub hi
  have hn : ¬ B ⊆ E.erase i := fun hs => notMem_erase _ _ (hs hi)
  have aux (j : α) (hj : j ∈ E \ B) :
      B.card < d ∧ ∀ w : α → K, Normalized F B w →
        ∑ u ∈ (E.erase j) \ B, w u = 1 := by
    obtain ⟨hjE,hjB⟩ := mem_sdiff.mp hj
    have hb := subset_erase.mpr ⟨hm.sub,hjB⟩
    have hne' : E.erase j ≠ E.erase i := fun hh => hn (hb.trans hh.subset)
    obtain ⟨ν,h1,hz,hoff⟩ := h.difference_row ha hv he (subface hef hiE)
      (subface hef hjE) hne' (erase_subset _ _) (erase_subset _ _)
    have hcv := missing_cell_at_facet hm hj hz (fun S hs hc hjs =>
      hoff S hc (fun hsu => hn (hs.trans hsu)) (fun hst => notMem_erase _ _ (hst hjs)))
    have hTc := (mem_shadow.mp (subface hef hjE)).1
    have hsmall : B.card < d := by
      by_contra! hlarge
      have heq := eq_of_subset_of_card_le hb (hTc.le.trans hlarge)
      rw [heq,show E.erase j \ E.erase j = ∅ by simp] at hcv
      have hzero : moment ν (E.erase j) = 0 := by simpa [cell,moment] using hcv
      exact zero_ne_one (hzero.symm.trans h1)
    exact ⟨hsmall,fun _ hw => zero_cell_normalizes hTc hb h1 hcv
      (fun S hs hc => hoff S hc (fun hh => hn (hs.trans hh))) hw⟩
  obtain ⟨_,A,hA,hEA⟩ := mem_shadow.mp hef
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ E ⊆ B from fun hh =>
    hm.absent A hA ((inter_eq_left.mpr hEA).trans (Subset.antisymm hh hm.sub)))
  exact ⟨(aux j hj).1,fun k hk => (aux k hk).2⟩

theorem PositiveSystem.classify (h : PositiveSystem K d F)
    (hd : 1 ≤ d) (hne : F.Nonempty) (ha : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hn : ∀ E ∈ shadow (d+1) F, ∀ B, Missing d F E B → B.Nonempty →
      ¬ BlockedTrace K d F E B) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨h.bound ha hv hl,?_,layer_eq_card⟩
  intro he
  refine (difference_shadow hd hne ha hv hl ?_).2.mp he
  intro A hA C hC
  by_contra! hlarge
  obtain ⟨E,hE,hec⟩ := exists_subset_card_eq (show d+1 ≤ (C \ A).card from hlarge)
  have hef := mem_shadow.mpr ⟨hec,C,hC,hE.trans sdiff_subset⟩
  obtain ⟨B,hB⟩ := exists_missing hv hec
  have hneB : B.Nonempty := by
    by_contra! heq
    exact hB.absent A hA ((disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hE).2).trans heq.symm)
  exact hn E hef B hB hneB (h.blocks ha hv he hef hB hneB)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PositiveSystem.blocks
#print axioms VCShadow.FieldProof.PositiveSystem.classify
