import Mathlib.Tactic

namespace Erdos564RootExtensions
open Finset

/-- Passing to a subset of rows only drops squares. The same columns
on the entire host can thus control the induced restricted energy. -/
theorem restricted_energy {X B : Type*} [DecidableEq X]
    (rows keep : Finset X) (cols : Finset B) (sub : keep ⊆ rows)
    (w : B → ℝ) (z : X → B → ℝ) :
    ∑ x ∈ keep, (∑ b ∈ cols, w b * z x b)^2 ≤
    ∑ b ∈ cols, ∑ d ∈ cols, (w b*w d)*(∑ x ∈ rows, z x b*z x d) := by
  calc
    _ ≤ ∑ x ∈ rows, (∑ b ∈ cols, w b*z x b)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ x ∈ rows, ∑ b ∈ cols, ∑ d ∈ cols, (w b*w d)*(z x b*z x d) := by
      apply sum_congr rfl
      intro x _
      simp only [pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro d _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      simp only [mul_sum]

theorem quadratic_discriminant {K : Type*} [CommRing K] (a b : K) :
    (-(a+b))^2 - 4*(a^2+b^2-a*b) = -3*(a-b)^2 := by ring

theorem unordered_pair_recovery {K : Type*} [Field K] {a b c d : K}
    (characteristic : (3:K) ≠ 0) (linear : a+b=c+d)
    (constantTerm : a^2+b^2-a*b=c^2+d^2-c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have triple_product : (3:K)*(a*b-c*d)=0 := by
    linear_combination (a+b+c+d)*linear - constantTerm
  have products := (mul_eq_zero.mp triple_product).resolve_left characteristic
  have roots : (a-c)*(a-d)=0 := by
    linear_combination a*linear - products
  rcases mul_eq_zero.mp roots with h | h
  · left
    constructor
    · exact sub_eq_zero.mp h
    · linear_combination linear - h
  · right
    constructor
    · exact sub_eq_zero.mp h
    · linear_combination linear - h

#print axioms restricted_energy
#print axioms quadratic_discriminant
#print axioms unordered_pair_recovery
end Erdos564RootExtensions
