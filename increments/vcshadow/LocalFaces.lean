import LocalMove

/-!
# Two exchanges in the shadow force co-occurrence

The conclusion applies already in dimension three under the
one-point hitting assumption on the smaller side.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {k : ℕ} {x y : α} {Z : Finset α}

theorem LocalFrame.cooccurs (h : LocalFrame k F Z) (hx : x ∉ Z) (hy : y ∉ Z) :
    2 ≤ (twins x y (shadow (k+1) F)).card ↔ y ∈ nbr x F :=
  ⟨fun hc => h.adjacent ⟨hx,hy,hc⟩,h.two_swaps⟩

theorem protected_near_two (α : Type*) [DecidableEq α] [Fintype α] :
    ProtectedNear α 2 :=
  fun _ _ hn ha hv hl _ hg => near_of_two (all_gap_one_classify hn ha hv hl hg)

theorem three_shadow_pair (ht : Tight 3 F) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (hl : Large 3 F) (hr : Retained 2 F Z)
    (hx : x ∉ Z) (hy : y ∉ Z) (hc : 2 ≤ (twins x y (shadow 3 F)).card) :
    ∃ z ∉ Z, z ≠ x ∧ z ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A :=
  (LocalFrame.of_tight (by decide : 2 ≤ 2) ht hac hv hl hr (protected_near_two α)).third
    ⟨hx,hy,hc⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.cooccurs
#print axioms VCShadow.FieldProof.three_shadow_pair
