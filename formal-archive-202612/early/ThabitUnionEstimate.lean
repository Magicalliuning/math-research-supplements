import ThabitPeriodTail
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Fin.VecNotation

/-! A finite union estimate with natural quotients and a rational leading coefficient. -/

namespace ThabitUnionEstimate

open Finset

/-- Entry `i` bounds the period at index `6 + i` from below. -/
def initialPeriodLower : Fin 9 → ℕ := ![95, 191, 348, 204, 1476, 3071, 5580, 9820, 11748]

private theorem coefficient_lt (d : ℕ → ℕ) (U : ℕ) (hU : 36 ≤ U)
    (hpos : ∀ m ≥ 6, 0 < d m) (hinit : ∀ i : Fin 9, initialPeriodLower i ≤ d (6 + i))
    (hmid : ∀ m ∈ Ico 15 36, 10000 ≤ d m) (htail : ∀ m ≥ 36, m * (m / 2 + 1) ≤ d m) :
    (3780 : ℚ) / 5060 + ∑ m ∈ Ico 6 U, (3 : ℚ) / d m < 199 / 200 := by
  let f (m : ℕ) := (3 : ℚ) / d m
  have hhead : ∑ m ∈ Ico 6 15, f m ≤ ∑ i : Fin 9, (3 : ℚ) / initialPeriodLower i := by
    rw [sum_Ico_eq_sum_range, sum_range]
    apply sum_le_sum
    intro i _
    have htablePos : ∀ j : Fin 9, 0 < initialPeriodLower j := by decide
    have hp : (0 : ℚ) < initialPeriodLower i := by exact_mod_cast htablePos i
    have hd : (0 : ℚ) < d (6 + i) := by exact_mod_cast hpos (6 + i) (by omega)
    apply (div_le_div_iff₀ hd hp).2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hinit i) (by norm_num)
  have htable : (∑ i : Fin 9, (3 : ℚ) / initialPeriodLower i) =
      3 / 95 + 3 / 191 + 3 / 348 + 3 / 204 + 3 / 1476 + 3 / 3071 +
      3 / 5580 + 3 / 9820 + 3 / 11748 := by decide +kernel
  have hmiddle : ∑ m ∈ Ico 15 36, f m ≤ (63 : ℚ) / 10000 := calc
    _ ≤ ∑ _m ∈ Ico 15 36, (3 : ℚ) / 10000 := by
      apply sum_le_sum
      intro m hm
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℚ) < 10000)
        (by exact_mod_cast hmid m hm)
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; norm_num
  change (3780 : ℚ) / 5060 + ∑ m ∈ Ico 6 U, f m < 199 / 200
  rw [← sum_Ico_consecutive f (by decide : 6 ≤ 36) hU,
    ← sum_Ico_consecutive f (by decide : 6 ≤ 15) (by decide : 15 ≤ 36)]
  rw [htable] at hhead
  have htotal := ThabitPeriodTail.head_add_tail_lt d U htail
  change _ + (∑ m ∈ Ico 36 U, f m) < _ at htotal
  linarith only [hhead, hmiddle, htotal]

/-- Bound one natural quotient while retaining its additive rounding allowance. -/
private theorem weighted_quotient_le (X p : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    ((↑(X / p) : ℚ) + 1) * a ≤ (a / p) * X + a := calc
  _ ≤ ((X : ℚ) / p + 1) * a := by gcongr; exact Nat.cast_div_le
  _ = _ := by ring

/-- The discrete union majorant has coefficient at most `199/200` for every finite cutoff `U ≥ 36`. -/
theorem union_estimate (d : ℕ → ℕ) (U X : ℕ) (hU : 36 ≤ U) (hX : 0 < X)
    (hpos : ∀ m ≥ 6, 0 < d m) (hinit : ∀ i : Fin 9, initialPeriodLower i ≤ d (6 + i))
    (hmid : ∀ m ∈ Ico 15 36, 10000 ≤ d m) (htail : ∀ m ≥ 36, m * (m / 2 + 1) ≤ d m) :
    (((X / 5060 + 1) * 3780 + ∑ m ∈ Ico 6 U, 3 * (X / d m + 1) : ℕ) : ℚ) ≤
      (199 / 200 : ℚ) * X + 3780 + 3 * U := by
  let s := Ico 6 U
  have hhead := weighted_quotient_le X 5060 3780 (by norm_num)
  have hsum : (∑ m ∈ s, (3 : ℚ) * (↑(X / d m) + 1)) ≤
      (∑ m ∈ s, (3 : ℚ) / d m) * X + (s.card : ℚ) * 3 := calc
    _ ≤ ∑ m ∈ s, ((3 : ℚ) / d m * X + 3) := by
      apply sum_le_sum
      intro m _
      simpa only [mul_comm (3 : ℚ) _] using weighted_quotient_le X (d m) 3 (by norm_num)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  have hcoeff := coefficient_lt d U hU hpos hinit hmid htail
  have hscaled := mul_le_mul_of_nonneg_right hcoeff.le (show (0 : ℚ) ≤ X by exact_mod_cast hX.le)
  have hcard : (s.card : ℚ) ≤ U := by
    exact_mod_cast (show s.card ≤ U by simp only [s, Nat.card_Ico]; omega)
  change ((3780 : ℚ) / 5060 + ∑ m ∈ s, (3 : ℚ) / d m) * X ≤ _ at hscaled
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_one, Nat.cast_ofNat]
  change (↑(X / 5060) + 1) * 3780 + (∑ m ∈ s, (3 : ℚ) * (↑(X / d m) + 1)) ≤ _
  linarith only [hhead, hsum, hscaled, hcard]

#print axioms union_estimate

end ThabitUnionEstimate
