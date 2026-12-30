import ThabitPrefix131778

/-! Size of any further classical Thābit pair, from the checked exponent cutoff. -/
namespace ThabitWitnessSize
open ThabitNumber (thabitNumber)
open ThabitIntervalSieve (Triple)

abbrev smaller (n : ℕ) := 2^n*thabitNumber (n-1)*thabitNumber n

/-- Translate a verified exponent bound into a bound for the smaller member. -/
theorem monotone_smaller : Monotone smaller := by
  intro i j h
  have pow_mono : Monotone (fun k : ℕ => (2:ℕ)^k) := by
    intro a b le; exact Nat.pow_le_pow_right (by decide) le
  have tmon : Monotone thabitNumber := by
    intro a b le; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (pow_mono le)) 1
  exact Nat.mul_le_mul (Nat.mul_le_mul (pow_mono h) (tmon (Nat.sub_le_sub_right h 1))) (tmon h)

/-- At least 119009 decimal digits are required in the smaller member. -/
theorem digits_lower {n : ℕ} (hn : 7<n) (pr : Triple n) : 10^119008 ≤ smaller n := by
  have lo := ThabitPrefix131778.witness_gt_131778 hn pr
  exact (show 10^119008 ≤ smaller 131779 by decide +kernel).trans (monotone_smaller lo)

#print axioms digits_lower
end ThabitWitnessSize
