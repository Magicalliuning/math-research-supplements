import ThabitMixedSeedPeriodBounds
import ThabitSmoothPeriodTables

/-! Combine the verified finite period bounds with the infinite-tail estimate. -/
namespace ThabitMixedSeedFrequencies
open Finset
open ThabitEarlierDivisors (period)
noncomputable abbrev thirdPeriod := ThabitThirdSeedPeriods.period

theorem sum_bound {U : ℕ} (large : 512 ≤ U) :
    (12620:ℚ)/15180 + (∑ m ∈ Ico 6 U, (3:ℚ)/period m) + 1/thirdPeriod 2 + (∑ m ∈ Ico 4 U, (1:ℚ)/thirdPeriod m) < 199/200 :=
  ThabitMixedSeedPeriodBounds.sum_bound ThabitSmoothPeriodTables.linear ThabitSmoothPeriodTables.quadratic large

#print axioms sum_bound
end ThabitMixedSeedFrequencies
