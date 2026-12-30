import AnchorRanks

/-!
# A common intermediate size after projection

A family of traces of VC dimension at most d can be counted by a
second family if each trace can be lifted to an m-set whose d-faces
all project into the second family. There is no condition on the VC
dimension of the chosen lifts.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F P G : Finset (Finset α)} {d m : ℕ} {Q S A : Finset α}

theorem fitted_bound (hdm : d ≤ m) (hv : P.vcDim ≤ d)
    (h : ∀ X ∈ P, ∃ L : Finset α, L.card = m ∧ Q ∩ L = X ∧
      ∀ T ⊆ L, T.card = d → Q ∩ T ∈ G) :
    P.card ≤ G.card := by
  classical
  let H := univ.filter fun L : Finset α => L.card = m ∧ ∀ T ⊆ L, T.card = d → Q ∩ T ∈ G
  have hm : ∀ L ∈ H, L.card = m := fun _ hL => (mem_filter.mp hL).2.1
  have hs : P ⊆ traces Q H := by
    intro X hx
    obtain ⟨L,hl,he,hg⟩ := h X hx
    exact mem_image.mpr ⟨L,mem_filter.mpr ⟨mem_univ _,hl,hg⟩,he⟩
  have ht : traces Q (shadow d H) ⊆ G := by
    intro Y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    obtain ⟨hc,L,hL,htl⟩ := mem_shadow.mp hT
    exact (mem_filter.mp hL).2.2 T htl hc
  have htr := (uniform_coherent hdm hm).transfer.restrict Q
  have hp : Transfer d P (traces Q (shadow d H))
      (fun S => (((m-S.card).choose (d-S.card)) : ℚ)) :=
    ⟨htr.nz,fun X hx => htr.rows X (hs hx)⟩
  exact (hp.bound hv).trans (card_le_card ht)

omit [Fintype α] in
theorem fit_inside (hl : (Q ∩ A).card ≤ m) (hu : m ≤ A.card) :
    ∃ L ⊆ A, L.card = m ∧ Q ∩ L = Q ∩ A := by
  obtain ⟨L,hql,hla,hc⟩ := exists_subsuperset_card_eq inter_subset_right hl hu
  exact ⟨L,hla,hc,Subset.antisymm (inter_subset_inter Subset.rfl hla)
    (subset_inter inter_subset_left hql)⟩

theorem fitted_projection (hdm : d ≤ m) (hv : F.vcDim ≤ d)
    (hi : ∀ A ∈ F, (Q ∩ A).card ≤ m) (hl : ∀ A ∈ F, m ≤ A.card) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card := by
  apply fitted_bound (Q := Q) hdm (traces_vc hv Q)
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨L,hla,hc,he⟩ := fit_inside (hi A ha) (hl A ha)
  exact ⟨L,hc,he,fun T ht htc => mem_image.mpr ⟨T,
    mem_shadow.mpr ⟨htc,A,ha,ht.trans hla⟩,rfl⟩⟩

omit [Fintype α] in
theorem complete_trace (hs : S ⊆ Q ∩ A)
    (hsize : S.card ≤ d) (hfill : d ≤ S.card + (A \ Q).card) (ha : A ∈ F) :
    S ∈ traces Q (shadow d F) := by
  have hsq := hs.trans inter_subset_left
  have hsa := hs.trans inter_subset_right
  have hd : Disjoint S (A \ Q) := disjoint_of_subset_left hsq disjoint_sdiff
  obtain ⟨T,hst,ht,hc⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := S) (s₂ := A \ Q)) hsize
      (by rw [card_union_of_disjoint hd];exact hfill)
  exact mem_image.mpr ⟨T,mem_shadow.mpr ⟨hc,A,ha,ht.trans (union_subset hsa sdiff_subset)⟩,
    Subset.antisymm (fun _ hh => (mem_union.mp (ht (mem_inter.mp hh).2)).resolve_right
      (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hh).1)) (subset_inter hsq hst)⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.fitted_bound
#print axioms VCShadow.FieldProof.fitted_projection
