import AllTraceGap

/-!
# One omission from a complete layer, in arbitrary dimension

A near-complete layer on its own support covers every smaller face.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {d k s : ℕ} {A Q T : Finset α} {x y : α}

def NearComplete (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ s : ℕ, k < s ∧ (usedPoints F).card = s + k ∧
    F ⊆ (usedPoints F).powersetCard s ∧
    ((usedPoints F).powersetCard s \ F).card ≤ 1

theorem near_of_layer (h : Layer k F) : NearComplete k F := by
  obtain ⟨s,W,hs,hw,rfl⟩ := h
  rw [NearComplete,layer_points hs hw]
  exact ⟨s,hs,hw,Subset.rfl,by simp⟩

theorem near_of_two (h : NearLayer F) : NearComplete 2 F := by
  rcases h with hl | ⟨s,X,hs,hw,_,he⟩
  · exact near_of_layer hl
  refine ⟨s,hs,hw,he.subset.trans sdiff_subset,?_⟩
  refine card_le_one.mpr ?_
  intro A ha B hb
  have hh (C : Finset α) (hc : C ∈ (usedPoints F).powersetCard s \ F) : C = X := by
    obtain ⟨hc',hn⟩ := mem_sdiff.mp hc
    by_contra hne
    exact hn (he.symm.subset (mem_sdiff.mpr ⟨hc',fun hu => hne (mem_singleton.mp hu)⟩))
  exact (hh _ ha).trans (hh _ hb).symm

theorem near_extends (hs : T ⊆ Q) (hc : T.card < s) (hq : s < Q.card)
    (hne : (Q.powersetCard s \ F).card ≤ 1) :
    ∃ U ∈ F, U.card = s ∧ T ⊆ U := by
  obtain ⟨U,htu,huq,hu⟩ := exists_subsuperset_card_eq hs hc.le hq.le
  by_cases hf : U ∈ F
  · exact ⟨U,hf,hu,htu⟩
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ U ⊆ T from fun h =>
    by have := card_le_card h;omega)
  obtain ⟨hiu,hit⟩ := mem_sdiff.mp hi
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ U from fun h =>
    by have := card_le_card h;omega)
  obtain ⟨hjq,hju⟩ := mem_sdiff.mp hj
  let V := insert j (U.erase i)
  have hvq : V ⊆ Q := insert_subset_iff.mpr ⟨hjq,(erase_subset _ _).trans huq⟩
  have hv : V.card = s := by
    unfold V
    rw [card_insert_of_notMem (fun hh => hju (mem_erase.mp hh).2),card_erase_add_one hiu,hu]
  have hvf : V ∈ F := by
    by_contra hn
    have heq := card_le_one.mp hne V (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hvq,hv⟩,hn⟩)
      U (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨huq,hu⟩,hf⟩)
    exact hju (heq.subset (mem_insert_self _ _))
  exact ⟨V,hvf,hv,(subset_erase.mpr ⟨htu,hit⟩).trans (subset_insert _ _)⟩

theorem NearComplete.fills (h : NearComplete k F) (hk : 1 ≤ k) :
    ∃ s : ℕ, k < s ∧ (usedPoints F).card = s+k ∧
      (∀ U ∈ F, U.card = s) ∧
      ∀ T ⊆ usedPoints F, T.card < s → ∃ U ∈ F, U.card = s ∧ T ⊆ U := by
  obtain ⟨s,hs,hw,hsub,he⟩ := h
  exact ⟨s,hs,hw,fun _ ha => (mem_powersetCard.mp (hsub ha)).2,
    fun _ ht hc => near_extends ht hc (by omega) he⟩

theorem CrossDistance.smaller (h : CrossDistance d F) (hk : k ≤ d) : CrossDistance k F :=
  fun A ha B hb hl => hk.trans (h A ha B hb hl)

theorem CrossDistance.exchange (h : CrossDistance d F) (hac : IsAC F) (x y : α) :
    CrossDistance d (twins x y F) := by
  apply (h.member x).sub
  intro U hu
  obtain ⟨hx,_,hU,_⟩ := twins_lift hac hu
  exact mem_memberSubfamily.mpr ⟨hU,hx⟩

def NearStatement (α : Type*) [DecidableEq α] (k : ℕ) : Prop :=
  ∀ F : Finset (Finset α), F.Nonempty → IsAC F → F.vcDim ≤ k → Large k F →
    CrossDistance k F → (shadow k F).card ≤ F.card+1 → NearComplete k F

theorem near_statement_two [Fintype α] : NearStatement α 2 :=
  fun _ hn ha hv hl _ hg => near_of_two (all_gap_one_classify hn ha hv hl hg)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.NearComplete.fills
#print axioms VCShadow.FieldProof.near_statement_two
