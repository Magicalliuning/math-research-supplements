import ThabitMixedSeedAllCutoffs
import ThabitMixedSeedFrequencies

/-! A positive lower density along square cutoffs survives every smaller whole
linear and third seed simultaneously. It supplies unbounded candidates for the
unrestricted smooth divisor-sum reformulation. -/
namespace ThabitMixedSeedDensity
open Finset Classical
open ThabitMixedSeedCounting (bad)
open ThabitMixedSeedFrequencies (thirdPeriod)
open ThabitEarlierDivisors (period)
open ThabitSmoothCompleteEscape (Clear)
open ThabitSmoothDivisorSums (Smooth)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)
open ArithmeticFunction

private theorem budget : ThabitMixedSeedEstimate.Budget := fun _ h => ThabitMixedSeedFrequencies.sum_bound h

theorem covered (k : ℕ) : ((bad (k^2)).card:ℚ) ≤ (199/200:ℚ)*k^2+12621+4*(4*k+512) :=
  ThabitMixedSeedEstimate.covered budget k

theorem unbounded (B : ℕ) : ∃ n>B, Clear n ∧ (Triple n ↔ Smooth (sigma 1 (product n))) :=
  ThabitMixedSeedEstimate.unbounded budget B

theorem survivors_lower (N : ℕ) : N ≤ 200*(ThabitMixedSeedAllCutoffs.survivors N).card + 3202*N.sqrt + 2934000 :=
  ThabitMixedSeedAllCutoffs.lower budget N

#print axioms survivors_lower
#print axioms covered
#print axioms unbounded
end ThabitMixedSeedDensity
