import ThabitOverlapConsequences
import ThabitMixedSeedDensity

/-! Whole earlier divisors fail to detect a positive proportion of composites. -/
namespace ThabitWholeSeedFailures
open ArithmeticFunction
open ThabitSmoothCompleteEscape (Clear)
open ThabitSmoothDivisorSums (Smooth)
open ThabitLogarithmicEscape (product)

private theorem budget : ThabitMixedSeedEstimate.Budget := fun _ h => ThabitMixedSeedFrequencies.sum_bound h

theorem survivors (N : ℕ) : 11*N ≤ 200*(ThabitMixedSeedAllCutoffs.survivors N).card+3222*N.sqrt+2939400 :=
  ThabitOverlapConsequences.survivors_lower budget N

theorem density : ∃ M, ∀ N ≥ M, 2*N ≤ 200*(ThabitOverlapConsequences.failures N).card+3222*N.sqrt+2952200 :=
  ThabitOverlapConsequences.failures_lower budget

theorem unbounded (B : ℕ) : ∃ n>B, 64 ≤ n ∧ Clear n ∧ ¬Smooth (sigma 1 (product n)) :=
  ThabitOverlapConsequences.unbounded budget B

#print axioms survivors
#print axioms density
#print axioms unbounded
end ThabitWholeSeedFailures
