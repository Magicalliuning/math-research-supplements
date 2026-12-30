import Mathlib

namespace RotationOverlap
open Finset

theorem common_term (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a+b)/2 - |a-b|/2 ∧
    (a+b)/2 - |a-b|/2 ≤ Real.sqrt (a*b) := by
  have h : 0 ≤ Real.sqrt (a*b) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  rcases le_total a b with hab|hab
  · rw [abs_of_nonpos (by linarith : a-b ≤ 0)]
    constructor
    · linarith
    nlinarith [mul_le_mul_of_nonneg_left hab ha]
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)]
    constructor
    · linarith
    nlinarith [mul_le_mul_of_nonneg_right hab hb]

theorem lower_pairing (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b ≤ (a+b)/2 * Real.sqrt (a*b) := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have h : Real.sqrt (a*b) ≤ (a+b)/2 := by
    nlinarith [sq_nonneg (a-b), Real.sqrt_nonneg (a*b)]
  nlinarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (a*b)), hs]

theorem bad_boxes (n k : ℝ) (hn : 0 ≤ n) (h : k ≤ n/4) :
    n/2 ≤ n-k ∧ n/4 ≤ (n-k)-k := by
  constructor <;> linarith

theorem exponential_test (a b r : ℝ) (ha : 0 ≤ a)
    (h : a ≤ r^2) :
    Real.sqrt (a*b) ≤ |r| * Real.sqrt b := by
  rw [Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)

theorem telescoping (a b e : ℕ → ℝ) (h0 : a 0 ≤ b 0)
    (h : ∀ n, a (n+1)-b (n+1) ≤ a n-b n+e n) (n : ℕ) :
    a n-b n ≤ ∑ i ∈ range n, e i := by
  induction n with
  | zero => simpa using sub_nonpos.mpr h0
  | succ n ih =>
    rw [sum_range_succ]
    linarith [h n]

end RotationOverlap
#print axioms RotationOverlap.common_term
#print axioms RotationOverlap.lower_pairing
#print axioms RotationOverlap.bad_boxes
#print axioms RotationOverlap.exponential_test
#print axioms RotationOverlap.telescoping
