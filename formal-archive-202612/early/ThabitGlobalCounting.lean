import ThabitCoprimeWheel

/-! An eventual strict 4.5 percent bound for all possible witnesses up to X. -/
namespace ThabitGlobalCounting
open ThabitIntervalSieve (Triple)
open ThabitCoprimeWheel (period capacity)

theorem eventually_below_nine_over_two_hundred : ∃ N : ℕ, ∀ X ≥ N, ∀ (indices : Finset ℕ),
    (∀ n∈indices, n≤X) → (∀ n∈indices, 7<n ∧ Triple n) → 200*indices.card<9*X := by
  refine ⟨(200*capacity+1)*period,?_⟩
  intro X lower indices inside prime
  have pos : 0 < period := by decide +kernel
  have quotient : 200*capacity+1 ≤ X/period := (Nat.le_div_iff_mul_le pos).mpr lower
  have slack : 200*capacity+1 ≤ 9*period := ThabitCoprimeWheel.fraction
  have allowance := Nat.mul_le_mul_left (X/period) slack
  have cover := Nat.mul_le_mul_left 200 (ThabitCoprimeWheel.prefix_count X indices inside prime)
  have division := Nat.div_mul_le_self X period
  nlinarith only [allowance,cover,division,quotient]

#print axioms eventually_below_nine_over_two_hundred
end ThabitGlobalCounting
