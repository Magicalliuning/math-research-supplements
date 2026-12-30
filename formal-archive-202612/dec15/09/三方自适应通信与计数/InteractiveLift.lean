import Mathlib.Tactic

namespace Erdos564InteractiveLift
open Finset

/-- Union cost for passing from terminal transcripts to possible input labels. -/
theorem transcript_bound {T X : Type*} [DecidableEq X]
    (S : Finset T) (fib : T → Finset X) (B : ℕ)
    (h : ∀ i ∈ S, (fib i).card ≤ B) :
    (S.biUnion fib).card ≤ S.card * B := by
  calc
    _ ≤ ∑ i ∈ S, (fib i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, B := sum_le_sum h
    _ = _ := by simp

/-- Projection bound for adaptive deletion. For each possible fixed projection
    the weighted contribution is bounded before choosing a projection. -/
theorem projection {X T : Type*} [DecidableEq X] (choices : Finset T)
    (e : T → Finset X) (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (A : Finset X) (h : A ⊆ choices.biUnion e) (b : ℝ)
    (hb : ∀ i ∈ choices, ∑ x ∈ e i, mass x ≤ b) :
    ∑ x ∈ A, mass x ≤ choices.card * b := by
  calc
    _ ≤ ∑ x ∈ choices.biUnion e, mass x :=
      sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hm x)
    _ ≤ ∑ i ∈ choices, ∑ x ∈ e i, mass x := by
      classical
      clear h hb
      induction choices using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hi : (insert a s).biUnion e = e a ∪ s.biUnion e := by
          ext x
          simp only [mem_biUnion, mem_insert, mem_union]
          grind
        rw [hi, sum_insert ha]
        have h0 : 0 ≤ ∑ x ∈ e a ∩ s.biUnion e, mass x :=
          sum_nonneg fun x _ => hm x
        have h1 : (∑ x ∈ e a ∪ s.biUnion e, mass x) +
            (∑ x ∈ e a ∩ s.biUnion e, mass x) =
            (∑ x ∈ e a, mass x) + ∑ x ∈ s.biUnion e, mass x := sum_union_inter
        linarith only [h0,h1,ih]
    _ ≤ ∑ _i ∈ choices, b := sum_le_sum hb
    _ = _ := by simp

/-- Limit of the leading exponent after grouping, before dropping lower terms. -/
theorem exponent (a c K ε : ℝ) (hk : 0 < K) (h : 8*a*c < ε*K) :
    4 * (a*K) * c * (1/K)^2 < ε/2 := by
  field_simp
  nlinarith

/-- Collision control for the projection of an arbitrary dependent rule. -/
theorem product_cost {I X : Type*} [DecidableEq I]
    (S : Finset I) (B : I → Finset X) (d : ℕ)
    (h : ∀ i ∈ S, (B i).card ≤ d) :
    (S.pi (fun i => B i)).card ≤ d^S.card := by
  rw [card_pi]
  calc
    _ ≤ ∏ _i ∈ S, d := prod_le_prod (fun _ _ => Nat.zero_le _) h
    _ = _ := prod_const _

#print axioms transcript_bound
#print axioms projection
#print axioms exponent
#print axioms product_cost
end Erdos564InteractiveLift
