import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational upper bounds for finite tails of reciprocals of Thabit periods. -/

namespace ThabitPeriodTail

open Finset

private theorem reciprocal_le_difference {m p : ℕ} (hm : 0 < m) (hp : m * (m / 2 + 1) ≤ p) :
    (3 : ℚ) / p ≤ 6 / m - 6 / (↑(m + 1) : ℚ) := by
  have hdouble : m * (m + 1) ≤ 2 * p := calc
    m * (m + 1) ≤ m * (2 * (m / 2 + 1)) := Nat.mul_le_mul_left m (by omega)
    _ = 2 * (m * (m / 2 + 1)) := by ac_rfl
    _ ≤ 2 * p := Nat.mul_le_mul_left 2 hp
  have hcross : (m : ℚ) * (m + 1) ≤ 2 * p := by exact_mod_cast hdouble
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hsucc : 0 < (m : ℚ) + 1 := by positivity
  have hp' : (0 : ℚ) < p := by exact_mod_cast (Nat.mul_pos hm (Nat.succ_pos _)).trans_le hp
  calc
    (3 : ℚ) / p ≤ 6 / ((m : ℚ) * (m + 1)) := by
      apply (div_le_div_iff₀ hp' (mul_pos hm' hsucc)).2
      linarith only [hcross]
    _ = 6 / m - 6 / (↑(m + 1) : ℚ) := by
      push_cast
      field_simp [hm'.ne', hsucc.ne']
      ring

/-- From any positive lower endpoint `B`, every finite tail is bounded by `6 / B`. -/
theorem tail_le_six_div (d : ℕ → ℕ) (B U : ℕ) (hB : 0 < B)
    (hd : ∀ m ≥ B, m * (m / 2 + 1) ≤ d m) :
    ∑ m ∈ Ico B U, (3 : ℚ) / d m ≤ 6 / B := by
  by_cases hBU : B ≤ U
  · calc
      ∑ m ∈ Ico B U, (3 : ℚ) / d m ≤ ∑ m ∈ Ico B U, (6 / m - 6 / (↑(m + 1) : ℚ)) := by
        apply sum_le_sum
        intro m hm
        have hBm := (mem_Ico.mp hm).1
        exact reciprocal_le_difference (hB.trans_le hBm) (hd m hBm)
      _ = 6 / B - 6 / (U : ℚ) := by
        simpa only [neg_sub_neg] using
          (sum_Ico_sub (f := fun m : ℕ => -((6 : ℚ) / m)) hBU)
      _ ≤ 6 / B := sub_le_self _ (by positivity)
  · rw [Ico_eq_empty_of_le (by omega : U ≤ B), sum_empty]
    positivity

/-- At `B = 36` the tail costs at most one sixth for every cutoff `U`. -/
theorem tail_le_one_sixth (d : ℕ → ℕ) (U : ℕ)
    (hd : ∀ m ≥ 36, m * (m / 2 + 1) ≤ d m) :
    ∑ m ∈ Ico 36 U, (3 : ℚ) / d m ≤ 1 / 6 := by
  calc
    _ ≤ 6 / (36 : ℚ) := tail_le_six_div d 36 U (by decide) hd
    _ = 1 / 6 := by norm_num

/-- The fixed head coefficients and the finite tail together cost strictly less than `199/200`. -/
theorem head_add_tail_lt (d : ℕ → ℕ) (U : ℕ)
    (hd : ∀ m ≥ 36, m * (m / 2 + 1) ≤ d m) :
    (3780 : ℚ) / 5060 +
      (3 / 95 + 3 / 191 + 3 / 348 + 3 / 204 + 3 / 1476 + 3 / 3071 +
        3 / 5580 + 3 / 9820 + 3 / 11748) +
      63 / 10000 + (∑ m ∈ Ico 36 U, (3 : ℚ) / d m) < 199 / 200 := by
  exact lt_of_le_of_lt (add_le_add_right (tail_le_one_sixth d U hd) _) (by norm_num)

#print axioms tail_le_six_div
#print axioms tail_le_one_sixth
#print axioms head_add_tail_lt

end ThabitPeriodTail
