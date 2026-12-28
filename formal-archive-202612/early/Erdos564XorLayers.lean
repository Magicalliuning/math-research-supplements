import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Erdos564XorLayers

open Finset

/-- Adding the two colour indicators keeps exactly the even Walsh terms. -/
theorem even_expansion {I : Type*} (s : Finset I) (x : I → ℚ) :
    (∏ i ∈ s, (1 + x i)) + (∏ i ∈ s, (1 + -x i)) =
      2 * ∑ t ∈ s.powerset.filter (fun t => Even t.card), ∏ i ∈ t, x i := by
  classical
  rw [prod_one_add, prod_one_add, ← sum_add_distrib, sum_filter, mul_sum]
  apply sum_congr rfl
  intro t _
  have negProd : (∏ i ∈ t, -x i) = (-1 : ℚ)^t.card * ∏ i ∈ t, x i := by
    simp only [← neg_one_mul (x _), prod_mul_distrib, prod_const]
  rw [negProd]
  by_cases h : Even t.card
  · simp [h, h.neg_one_pow, two_mul]
  · have ho : Odd t.card := Nat.not_even_iff_odd.mp h
    simp [h, ho.neg_one_pow]

/-- The empty character supplies the baseline for an even convolution power. -/
theorem even_sum_lower {I : Type*} [DecidableEq I] (s : Finset I) (a : I → ℚ)
    {i : I} (hi : i ∈ s) (ha : a i = 1) (n : ℕ) :
    1 ≤ ∑ j ∈ s, (a j) ^ (2*n) := by
  calc
    1 = (a i) ^ (2*n) := by simp [ha]
    _ ≤ ∑ j ∈ s, (a j) ^ (2*n) := by
      apply single_le_sum _ hi
      intro j _
      rw [pow_mul]
      positivity

/-- A positive product among three signs uses at least one positive sign. -/
theorem three_parities (a b c : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    1 + a*b*c ≤ (1+a) + (1+b) + (1+c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide

/-- Cancelling all two-B faces along an A-triangle leaves the two column signs. -/
theorem mixed_triangle (a b c d e f x y z : ℤ)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    (a*d*x*y)*(b*e*y*z)*(c*f*z*x) = (a*b*c)*(d*e*f) := by
  calc
    _ = (a*b*c)*(d*e*f)*x^2*y^2*z^2 := by ring
    _ = _ := by simp [hx, hy, hz]

/-- Each pair of touched pages contributes the original face plus the reserve
colour. A face in a single page already has the reserve colour. -/
theorem page_cancellation {I : Type*} (s : Finset I) (h c : ZMod 2)
    (hs : s.card = 1 ∨ s.card = 2 ∨ s.card = 3) (hpage : s.card = 1 → h = c) :
    h + (∑ _p ∈ s.powersetCard 2, (h + c)) = c := by
  rw [sum_const, card_powersetCard]
  rcases hs with one | two | three
  · simp [one, hpage one]
  · rw [two]
    fin_cases h <;> fin_cases c <;> change (_ : Fin 2) = _ <;> decide
  · rw [three]
    fin_cases h <;> fin_cases c <;> change (_ : Fin 2) = _ <;> decide

end Erdos564XorLayers
