import Mathlib.Tactic
namespace Erdos564Renewal
open Finset

/-- When a prefix is losing, forbid precisely the winning children. -/
theorem response {Word X : Type*} (choices : Word → Finset X) (B : ℕ)
    (loss : ¬∀ w, B ≤ (choices w).card) :
    ∃ w, ∃ bad : Finset X, bad.card < B ∧ ∀ x, x ∉ bad → x ∉ choices w := by
  push Not at loss
  obtain ⟨w, hw⟩ := loss
  exact ⟨w, choices w, hw, fun _ h => h⟩

/-- Following the recorded responses cannot finish in a winning state. -/
theorem descend (win : ℕ → Prop) (n : ℕ) (start : ¬win 0)
    (step : ∀ i < n, ¬win i → ¬win (i+1)) : ¬win n := by
  induction n with
  | zero => exact start
  | succ j ih => exact step j (by omega) (ih (fun i hi => step i (by omega)))

/-- Filter by all lower-level bad-neighbour lists and the used people. -/
theorem retain {I X : Type*} [DecidableEq X] (idx : Finset I)
    (bad : I → Finset X) (avail used : Finset X) (B : ℕ)
    (choices : B ≤ avail.card)
    (budget : 2*(used.card + ∑ i ∈ idx, (bad i).card) ≤ B) :
    B ≤ 2*(avail \ (used ∪ idx.biUnion bad)).card := by
  let T := used ∪ idx.biUnion bad
  have h : avail ⊆ (avail \ T) ∪ T := by
    intro x hx
    by_cases ht : x ∈ T
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)
  have h0 : T.card ≤ used.card + ∑ i ∈ idx, (bad i).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have h1 := card_le_card h
  have h2 := card_union_le (avail \ T) T
  change B ≤ 2*(avail \ T).card
  omega

/-- The candidate loss uses the *relative* scales at consecutive levels. -/
theorem exponents (t : ℕ) (s : ℝ) (hs : 0 < s) :
    (6*(t:ℝ)+1)*s + 4*s < (6*((t:ℝ)+1)+1)*s := by linarith

#print axioms response
#print axioms descend
#print axioms retain
#print axioms exponents
end Erdos564Renewal
