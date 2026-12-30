import LocalFaces

/-!
# Nonempty traces after deleting one set from a layer

Among any k+2 points on the support of a near-complete k-codimensional
layer one can find k+1 points carrying all the nonempty traces. Two
points from the exceptional set avoid loss of a singleton trace, and
leaving one out avoids loss of the full trace.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k s : ℕ} {W R E T M : Finset α}

theorem replace_trace (hw : W.card = s+k)
    (hc : E.card = k+1) (hm : M ∈ W.powersetCard s)
    (hb : 2 ≤ (E ∩ M).card) (hn : ¬ M ⊆ E) :
    ∃ U ∈ W.powersetCard s, U ≠ M ∧ E ∩ U = E ∩ M := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hn
  obtain ⟨him,hie⟩ := mem_sdiff.mp hi
  obtain ⟨hmw,hmc⟩ := mem_powersetCard.mp hm
  have hcnt := card_union_add_card_inter E M
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ W ⊆ E ∪ M from fun ht =>
    by have := card_le_card ht;omega)
  obtain ⟨hjw,hjn⟩ := mem_sdiff.mp hj
  obtain ⟨hje,hjm⟩ := not_or.mp (fun hh => hjn (mem_union.mpr hh))
  have hh : j ∉ M.erase i := fun ht => hjm (mem_erase.mp ht).2
  have hmem : insert j (M.erase i) ∈ W.powersetCard s :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hjw,(erase_subset _ _).trans hmw⟩,
      by rw [card_insert_of_notMem hh,card_erase_add_one him,hmc]⟩
  refine ⟨_,hmem,fun eq => hjm (eq.subset (mem_insert_self _ _)),?_⟩
  rw [inter_insert_of_notMem hje]
  ext a
  have hne : a ∈ E → a ≠ i := fun ha e => hie (e ▸ ha)
  simp only [mem_inter,mem_erase]
  tauto

theorem NearComplete.window (h : NearComplete k F) (hk : 2 ≤ k)
    (hr : R ⊆ usedPoints F) (hc : k+2 ≤ R.card) :
    ∃ E ⊆ R, E.card = k+1 ∧
      ∀ T ⊆ E, T.Nonempty → ∃ U ∈ F, E ∩ U = T := by
  let W := usedPoints F
  obtain ⟨s,hs,hw,_,hgap⟩ := h
  change W.card = s+k at hw
  change (W.powersetCard s \ F).card ≤ 1 at hgap
  by_cases hfull : W.powersetCard s ⊆ F
  · obtain ⟨E,he,hec⟩ := exists_subset_card_eq (show k+1 ≤ R.card by omega)
    refine ⟨E,he,hec,?_⟩
    intro T ht hne
    obtain ⟨U,hu,heq⟩ := layer_nonempty_trace hs hw (he.trans hr) hec ht hne
    exact ⟨U,hfull hu,heq⟩
  obtain ⟨M,hm⟩ := sdiff_nonempty.mpr hfull
  have hmw := (mem_powersetCard.mp (mem_sdiff.mp hm).1).1
  have hmc := (mem_powersetCard.mp (mem_sdiff.mp hm).1).2
  have hcnt := card_union_add_card_inter R M
  have hle := card_le_card (union_subset (show R ⊆ W from hr) hmw)
  obtain ⟨P,hp,hpc⟩ := exists_subset_card_eq (show 2 ≤ (R ∩ M).card by omega)
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ M ⊆ P from fun ht =>
    by have := card_le_card ht;omega)
  have hsub := subset_erase.mpr ⟨hp.trans inter_subset_left,(mem_sdiff.mp hi).2⟩
  obtain ⟨E,hpe,her,hec⟩ := exists_subsuperset_card_eq hsub
    (show P.card ≤ k+1 by omega) (by rw [card_erase_eq_ite];split <;> omega)
  have he := her.trans (erase_subset _ _)
  have hn : ¬ M ⊆ E := fun hme => notMem_erase _ _ (her (hme (mem_sdiff.mp hi).1))
  have hb := hpc.ge.trans (card_le_card (subset_inter hpe (hp.trans inter_subset_right)))
  have hgood (U : Finset α) (hu : U ∈ W.powersetCard s) (hne : U ≠ M) : U ∈ F := by
    by_contra hh
    exact hne (card_le_one.mp hgap U (mem_sdiff.mpr ⟨hu,hh⟩) M hm)
  refine ⟨E,he,hec,?_⟩
  intro T ht hne
  obtain ⟨U,hu,heq⟩ := layer_nonempty_trace hs hw (he.trans hr) hec ht hne
  by_cases he' : U = M
  · subst U
    obtain ⟨V,hv,hvm,hve⟩ := replace_trace hw hec hu hb hn
    exact ⟨V,hgood V hv hvm,hve.trans heq⟩
  exact ⟨U,hgood U hu he',heq⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.NearComplete.window
