import Mathlib.Tactic

/-! Extracting a balanced tree from a large subset of the iterated square.
The row estimate and the solution of the resulting recurrence. -/

namespace TowerBound
open Finset

theorem rows {I : Type*} (X : Finset I) (a : I → ℕ) (W U L : ℕ)
    (blocks : X.card ≤ U) (within : ∀ i ∈ X, a i ≤ U)
    (many : (X.filter (fun i => W ≤ a i)).card ≤ L) :
    ∑ i ∈ X, a i ≤ U * (W-1 + L) := by
  let Y := X.filter (fun i => W ≤ a i)
  calc
    _ ≤ ∑ i ∈ X, ((W-1) + if W ≤ a i then U else 0) := by
      apply sum_le_sum
      intro i hi
      split
      · exact le_trans (within i hi) (Nat.le_add_left _ _)
      · omega
    _ = X.card * (W-1) + Y.card * U := by
      rw [sum_add_distrib,← sum_filter]
      simp [Y]
    _ ≤ U * (W-1 + L) := by
      rw [mul_add,mul_comm U L]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ blocks) (Nat.mul_le_mul_right _ many)

def P (j r : ℕ) := ∑ i ∈ range r, j.choose i

theorem pascal (j r : ℕ) : P (j+1) (r+1) = P j (r+1) + P j r := by
  unfold P
  rw [sum_range_succ' (fun i => (j+1).choose i),sum_range_succ' (fun i => j.choose i)]
  simp only [Nat.choose_succ_succ', sum_add_distrib,Nat.choose_zero_right]
  omega

theorem estimate (F : ℕ → ℕ → ℕ) (B : ℕ) (pos : 0 < B)
    (seed : ∀ r, F 0 (r+1) ≤ B) (one : ∀ j, F j 1 ≤ B)
    (recurrence : ∀ j r, 1 ≤ r →
      F (j+1) (r+1) ≤ F j (r+1) * (B-1 + F j r))
    (j r : ℕ) (hr : 1 ≤ r) : 2 * F j r ≤ (2*B)^(P j r) := by
  induction j generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      have init : P 0 (r+1) = 1 := by
        unfold P
        rw [sum_range_succ']
        simp
      rw [init,pow_one]
      exact Nat.mul_le_mul_left _ (seed r)
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      by_cases z : r = 0
      · subst r
        simp only [P,zero_add,sum_range_one,Nat.choose_zero_right,pow_one]
        exact Nat.mul_le_mul_left _ (one _)
      have pr : 1 ≤ r := by omega
      have low : 1 ≤ P j r := by
        have h := single_le_sum (s := range r) (f := fun i => j.choose i)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr pr)
        simpa [P] using h
      have b : 2 * B ≤ (2 * B)^P j r :=
        le_trans (by rw [pow_one] : 2 * B ≤ (2 * B)^1)
          (Nat.pow_le_pow_right (by omega) low)
      have l : B - 1 + F j r ≤ (2 * B)^P j r := by
        have := ih r pr
        omega
      calc
        _ ≤ 2 * (F j (r+1) * (B-1 + F j r)) := Nat.mul_le_mul_left 2 (recurrence _ _ pr)
        _ ≤ (2 * B)^P j (r+1) * (2 * B)^P j r := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul (ih _ (by omega)) l
        _ = _ := by rw [pascal,pow_add]

theorem weighted (x : ℝ) (hx : 0 ≤ x) (small : x ≤ 1) (j r : ℕ) :
    x^r * (P j r : ℝ) ≤ (1+x)^j := by
  induction j generalizing r with
  | zero =>
    cases r with
    | zero => simp [P]
    | succ r =>
      have init : P 0 (r+1) = 1 := by
        unfold P
        rw [sum_range_succ']
        simp
      rw [init,Nat.cast_one,mul_one,pow_zero]
      exact pow_le_one₀ hx small
  | succ j ih =>
    cases r with
    | zero => simp only [P,range_zero,sum_empty,Nat.cast_zero,mul_zero]; positivity
    | succ r =>
      calc
        _ = x^(r+1) * P j (r+1) + x * (x^r * P j r) := by
          rw [pascal,Nat.cast_add,pow_succ]
          ring
        _ ≤ (1+x)^j + x * (1+x)^j := add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih r) hx)
        _ = _ := by rw [pow_succ]; ring

#print axioms weighted
#print axioms rows
#print axioms pascal
#print axioms estimate
end TowerBound
