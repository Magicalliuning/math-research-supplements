import TraceLink

/-!
# A one-unit bound on every projection at separation d-1

The extra coordinate is specifically the empty trace. Its presence in
the projected shadow removes the entire allowance.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {k d : ℕ} {Q : Finset α}

theorem project_insert_empty (G : Finset (Finset α)) (x : α) :
    project x (insert ∅ G) = insert ∅ (project x G) := by
  simp [project]

theorem single_credit (hr : CrossDistance k F) (hv : (traces Q F).vcDim ≤ k+1)
    (hl : ∀ A ∈ F, k+1 ≤ A.card) :
    (traces Q F).card ≤ (insert ∅ (traces Q (shadow (k+1) F))).card := by
  induction Q using Finset.induction_on with
  | empty =>
    have hs : traces ∅ F ⊆ {∅} := by
      intro A ha
      obtain ⟨B,_,rfl⟩ := mem_image.mp ha
      simp
    exact card_le_card (hs.trans (singleton_subset_iff.mpr (mem_insert_self _ _)))
  | @insert x Q hx ih =>
    have hh := (hr.paired_count hv hl (mem_insert_self x Q)).trans
      (card_le_card (paired_shadow hr (mem_insert_self _ _)))
    have h1 := section_count x (traces (insert x Q) F)
    have h2 := section_count x (insert ∅ (traces (insert x Q) (shadow (k+1) F)))
    have h3 := project_vc hv x
    rw [project_traces,erase_insert hx] at h1 h3
    rw [project_insert_empty,project_traces,erase_insert hx] at h2
    have h4 := ih h3
    omega

theorem single_credit_all (hr : CrossDistance k F) (hv : F.vcDim ≤ k+1)
    (hl : ∀ A ∈ F, k+1 ≤ A.card) (Q : Finset α) :
    (traces Q F).card ≤ (traces Q (shadow (k+1) F)).card + 1 :=
  (single_credit hr (traces_vc hv Q) hl).trans (card_insert_le _ _)

theorem cut_one [Fintype α] (hr : CrossDistance k F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (x y : α) :
    (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card+1 := by
  rw [cut_as_trace,cut_as_trace]
  exact single_credit_all hr hv (fun A ha => Nat.le_of_succ_le (hl A ha)) _

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.single_credit
#print axioms VCShadow.FieldProof.single_credit_all
#print axioms VCShadow.FieldProof.cut_one
