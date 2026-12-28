import ThabitWitnessSize
import ThabitPrefix141390

/-! Translate the stronger certified exponent bound into a decimal size bound. -/
namespace ThabitWitnessMinimum
open ThabitWitnessSize (smaller monotone_smaller)

theorem digits_lower {n : ℕ} (hn : 7<n) (hp : ThabitIntervalSieve.Triple n) :
    10^127689 ≤ smaller n := by
  have lo := ThabitPrefix141390.witness_gt_141390 hn hp
  exact (show 10^127689 ≤ smaller 141391 by decide +kernel).trans (monotone_smaller lo)

#print axioms digits_lower
end ThabitWitnessMinimum
