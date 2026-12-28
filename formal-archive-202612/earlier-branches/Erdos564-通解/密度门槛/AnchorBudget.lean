import Mathlib.Tactic

/-! Counting the expensive vertices of an ordered k-set. -/
namespace AnchorBudget
open Finset

variable {V E : Type*} 

/-- Each pair of expensive vertices is in at least k - 2 missing triples.
A missing triple accounts for at most three pairs. -/
theorem charge (P : Finset (Finset V)) (M : Finset E)
    (inc : Finset V → E → Prop)
    [∀ p e, Decidable (inc p e)] (b k : ℕ) (n : 2 * P.card = b * (b-1))
    (lo : ∀ p ∈ P, k-2 ≤ (M.filter (inc p)).card)
    (hi : ∀ e ∈ M, (P.filter fun p => inc p e).card ≤ 3) :
    b * (b-1) * (k-2) ≤ 6*M.card := by
  have lower : ∑ _p ∈ P, (k-2) ≤ ∑ p ∈ P, ∑ e ∈ M, if inc p e then 1 else 0 := by
    apply sum_le_sum
    intro p hp
    simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one] using lo p hp
  have upper : (∑ e ∈ M, ∑ p ∈ P, if inc p e then 1 else 0) ≤ ∑ _e ∈ M, 3 := by
    apply sum_le_sum
    intro e he
    simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one] using hi e he
  rw [sum_comm] at upper
  have h := lower.trans upper
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  rw [← n]
  linarith

/-- Expense bound, including the case of just one expensive position. -/
theorem bits (b k m A B : ℕ) (hk : 4 ≤ k)
    (H : b * (b-1) * (k-2) ≤ 6*m)
    (big : 4096 * (A+B^2+1) * k ≤ m) :
    4 * ((A+3)*k+B*b*k) ≤ m := by
  have step : b^2*k ≤ 24*m := by
    by_cases e : b ≤ 1
    · have h : b^2 ≤ 1 := by nlinarith
      nlinarith [Nat.mul_le_mul_right k h]
    have t : b^2 ≤ 2*(b*(b-1)) := by
      have : b-1+1 = b := by omega
      nlinarith
    have p : k ≤ 2*(k-2) := by omega
    nlinarith [Nat.mul_le_mul t p]
  have x : 1536*B^2*k ≤ m := by nlinarith
  have y : (8*B*b*k)^2 ≤ m^2 := by
    nlinarith [Nat.mul_le_mul x step]
  have z : 8*B*b*k ≤ m := by nlinarith
  nlinarith

/-- The forward neighbourhood has size at most twice the number of
edges assigned to the vertex. -/
theorem forward [DecidableEq V] (L : Finset E) (ends : E → Finset V) (d : ℕ)
    (small : L.card ≤ d) (pair : ∀ e ∈ L, (ends e).card ≤ 2) :
    (L.biUnion ends).card ≤ 2*d := by
  apply (card_biUnion_le).trans
  have h : ∑ e ∈ L, (ends e).card ≤ ∑ _e ∈ L, 2 := sum_le_sum pair
  rw [sum_const, smul_eq_mul] at h
  omega

#print axioms charge
#print axioms bits
#print axioms forward
end AnchorBudget
