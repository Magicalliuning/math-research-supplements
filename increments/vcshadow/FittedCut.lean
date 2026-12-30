import FittedDouble
import AnchorReduction

/-!
# Quantitative obstructions to the one-point projection bound

An excess in a projection needs large traces even after all rows
short enough to fit are counted. In an adjacent-rank family, all the
excess must be covered by top members avoiding both deleted points.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m d : ℕ} {Q R : Finset α} {x y : α}

def oversize (m : ℕ) (Q : Finset α) (F : Finset (Finset α)) :=
  (traces Q F).filter (fun A => m < A.card)

theorem excess_bound (hd : d ≤ m) (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, m ≤ A.card)
    (Q : Finset α) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card + (oversize m Q F).card := by
  let P := (traces Q F).filter (fun A => ¬ m < A.card)
  have h1 : P.card ≤ (traces Q (shadow d F)).card := by
    apply fitted_bound (Q := Q) hd (subfamily_vc (traces_vc hv Q) (filter_subset _ _))
    intro X hx
    obtain ⟨hX,hn⟩ := mem_filter.mp hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    obtain ⟨L,hla,hc,he⟩ := fit_inside (le_of_not_gt hn) (hl A ha)
    exact ⟨L,hc,he,fun T ht htc => mem_image.mpr ⟨T,
      mem_shadow.mpr ⟨htc,A,ha,ht.trans hla⟩,rfl⟩⟩
  have he : (oversize m Q F).card + P.card = (traces Q F).card :=
    card_filter_add_card_filter_not (s := traces Q F) (fun A => m < A.card)
  omega

theorem adjacent_excess (hd : d ≤ m) (hv : F.vcDim ≤ d)
    (h : ∀ A ∈ F, A.card = m ∨ A.card = m+1) (x y : α) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card +
      (F.filter fun A => A.card = m+1 ∧ x ∉ A ∧ y ∉ A).card := by
  rw [cut_as_trace,cut_as_trace]
  refine (excess_bound hd hv (fun A ha => by have := h A ha;omega) _).trans
    (Nat.add_le_add_left (card_le_card ?_) _)
  intro X hx
  obtain ⟨hX,hc⟩ := mem_filter.mp hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
  have hh := h A ha
  have hsub : ((univ.erase x).erase y ∩ A) ⊆ A := inter_subset_right
  have hle := card_le_card hsub
  have he := eq_of_subset_of_card_le hsub (by omega)
  have hs : A ⊆ (univ.erase x).erase y := he.symm.subset.trans inter_subset_left
  rw [he]
  exact mem_filter.mpr ⟨ha,by omega,
    fun hh => notMem_erase _ _ (mem_erase.mp (hs hh)).2,fun hh => notMem_erase _ _ (hs hh)⟩

theorem tight_fitted_traces {k : ℕ} (hd : k+1 ≤ m) (hv : F.vcDim ≤ k+1)
    (hac : IsAC F) (hl : Large (k+1) F) (ht : Tight (k+1) F)
    (hs : SolvesAt α k) (hmin : ∀ A ∈ F, m ≤ A.card)
    (hfit : ∀ A ∈ F, ((univ.erase x).erase y ∩ A).card ≤ m)
    (hr : R ⊆ (univ.erase x).erase y) :
    (traces R F).card = (traces R (shadow (k+1) F)).card := by
  have h1 := reverse_cut hs hac hv hl ht x y
  rw [cut_as_trace,cut_as_trace] at h1
  have h2 := fitted_deficit hd hv hfit hmin hr
  have h3 := fitted_projection (Q := R) hd hv (fun A ha =>
    (card_le_card (inter_subset_inter hr Subset.rfl)).trans (hfit A ha)) hmin
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.excess_bound
#print axioms VCShadow.FieldProof.adjacent_excess
#print axioms VCShadow.FieldProof.tight_fitted_traces
