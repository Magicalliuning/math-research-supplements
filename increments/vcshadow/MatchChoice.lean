import TwoSidedTrace

/-!
# Choosing one representative from each matched edge

Use the negative target on a selected class, the positive tail on
its complement. This preserves incomparability exactly when any
matched tail contained in a selected target is selected as well.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F R D : Finset (Finset α)}
    {x : α} {k d : ℕ} {U V : Finset α} {f : Finset α → Finset α}

structure Matching (F : Finset (Finset α)) (x : α) (R : Finset (Finset α))
    (f : Finset α → Finset α) : Prop where
  tails : R ⊆ F.memberSubfamily x
  distinct : Set.InjOn f R
  target : ∀ U ∈ R, f U ∈ extensions F x U

def selects (R D : Finset (Finset α)) (f : Finset α → Finset α) :=
  (R \ D) ∪ D.image f

def ClosedSelection (R D : Finset (Finset α)) (f : Finset α → Finset α) : Prop :=
  ∀ U ∈ D, ∀ V ∈ R, V ⊆ f U → V ∈ D

theorem Matching.right (h : Matching F x R f) (hu : U ∈ R) :
    f U ∈ F.nonMemberSubfamily x := (mem_filter.mp (h.target _ hu)).1

theorem Matching.count (h : Matching F x R f) (ha : IsAC F) (hd : D ⊆ R) :
    (selects R D f).card = R.card := by
  have hh : Disjoint (R \ D) (D.image f) := by
    refine disjoint_left.mpr ?_
    intro A hA hm
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hm
    exact no_reverse ha (h.tails (mem_sdiff.mp hA).1) (h.right (hd hu)) Subset.rfl
  have hi : Set.InjOn f D := fun _ hu _ hv => h.distinct (hd hu) (hd hv)
  rw [selects,card_union_of_disjoint hh,card_image_of_injOn hi,card_sdiff_add_card_eq_card hd]

theorem Matching.ac_iff (h : Matching F x R f) (ha : IsAC F) (hd : D ⊆ R) :
    IsAC (selects R D f) ↔ ClosedSelection R D f := by
  constructor
  · intro hac A hA B hB hsub
    by_contra hn
    have he := hac B (mem_union_left _ (mem_sdiff.mpr ⟨hB,hn⟩)) (f A)
      (mem_union_right _ (mem_image_of_mem f hA)) hsub
    exact no_reverse ha (h.tails hB) (h.right (hd hA)) he.symm.subset
  intro hc A hA B hB hs
  rcases mem_union.mp hA with hA | hA
  · obtain ⟨haR,haD⟩ := mem_sdiff.mp hA
    rcases mem_union.mp hB with hB | hB
    · exact link_ac ha x _ (h.tails haR) _ (h.tails (mem_sdiff.mp hB).1) hs
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hB
    exact (haD (hc _ hu _ haR hs)).elim
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
  rcases mem_union.mp hB with hB | hB
  · exact (no_reverse ha (h.tails (mem_sdiff.mp hB).1) (h.right (hd hu)) hs).elim
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hB
  exact ha _ (mem_extensions.mp (h.target _ (hd hu))).1 _
    (mem_extensions.mp (h.target _ (hd hv))).1 hs

theorem Matching.bound (h : Matching F x R f) (ha : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (hs : SolvesAt α k) (hd : D ⊆ R) (hc : ClosedSelection R D f)
    (hp : ∀ U ∈ R \ D, Realized (k+1) (F.nonMemberSubfamily x) U)
    (hn : ∀ U ∈ D, Realized (k+1) (F.memberSubfamily x) (f U)) :
    R.card ≤ budget (k+1) F x := by
  have hrep (U : Finset α) (hu : U ∈ selects R D f) : Both (k+1) F x U := by
    rcases mem_union.mp hu with h1 | h1
    · exact ⟨realized_self (h.tails (mem_sdiff.mp h1).1) _,hp U h1⟩
    obtain ⟨V,hV,rfl⟩ := mem_image.mp h1
    exact ⟨hn V hV,realized_self (h.right (hd hV)) _⟩
  have hsize : Large k (selects R D f) := by
    intro A hA
    rcases mem_union.mp hA with h1 | h1
    · obtain ⟨hF,hx⟩ := mem_memberSubfamily.mp (h.tails (mem_sdiff.mp h1).1)
      have := hl _ hF
      rw [card_insert_of_notMem hx] at this
      omega
    obtain ⟨V,hV,rfl⟩ := mem_image.mp h1
    have := hl _ (mem_extensions.mp (h.target _ (hd hV))).1
    omega
  have hh := (both_bound hv hs ((h.ac_iff ha hd).mpr hc) hsize hrep).1
  rwa [h.count ha hd] at hh

end VCShadow.Descent
#print axioms VCShadow.Descent.Matching.ac_iff
#print axioms VCShadow.Descent.Matching.bound
