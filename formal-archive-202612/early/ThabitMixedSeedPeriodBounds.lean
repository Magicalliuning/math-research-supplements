import ThabitCoefficientPeriods
import ThabitThirdSeedPeriods
import ThabitMixedSeedBudget
import ThabitDensityEscape

/-! Certified majorants for all marginal densities in the two-seed sieve. -/
namespace ThabitMixedSeedPeriodBounds
open Finset
open ThabitMixedSeedBudget (linearLower thirdLower)
open ThabitEarlierDivisors (period)
open ThabitPrimeSieve (third)
noncomputable abbrev thirdPeriod := ThabitThirdSeedPeriods.period

private theorem linear_return (m : ℕ) : 2^(period m)≡1 [MOD ThabitNumber.thabitNumber m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [period,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using pow_orderOf_eq_one (2 : ZMod (ThabitNumber.thabitNumber m))

private theorem third_return (m : ℕ) : 2^(2*thirdPeriod m)≡1 [MOD third m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,show (2:ZMod (third m))^2=4 by norm_num] using
    (show (4:ZMod (third m))^(thirdPeriod m)=1 from pow_orderOf_eq_one _)

private theorem third_large {m b : ℕ} (hm : 0 < m) (cert : ThabitCoefficientPeriods.certify 9 (2*m-1) b=true) : b < 2*thirdPeriod m :=
  ThabitCoefficientPeriods.sound (by decide) (by omega) cert (by have := ThabitThirdSeedPeriods.positive hm; change 0 < 2*ThabitThirdSeedPeriods.period m; omega) (third_return m)

private theorem linear_bound (tabL : ∀ {j : ℕ}, 36 ≤ j → j < 512 → ThabitCoefficientPeriods.certify 3 j 100000 = true) {m : ℕ} (mem : m∈Ico 6 512) : linearLower m ≤ period m := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  unfold linearLower
  split
  · rename_i b; exact (ThabitSieveFrequencies.order_eq_table_to_35 _ (by omega) (by omega)).ge
  · rename_i b
    have good := tabL (j:=m) (by omega) hi
    exact (ThabitCoefficientPeriods.sound (by decide) (by omega) good (ThabitEarlierDivisors.period_pos (by omega)) (linear_return m)).le

private theorem third_bound (tabT : ∀ {j : ℕ}, 10 ≤ j → j < 512 → ThabitCoefficientPeriods.certify 9 (2*j-1) 100000 = true) {m : ℕ} (mem : m∈Ico 4 512) : thirdLower m ≤ thirdPeriod m := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  by_cases small : m < 10
  · interval_cases m
    · exact (ThabitThirdResidueClass.order_of_test (d:=third 4) (t:=575) (by decide +kernel)).ge
    · exact (ThabitThirdResidueClass.order_of_test (d:=third 5) (t:=540) (by decide +kernel)).ge
    · exact (ThabitThirdResidueClass.order_of_test (d:=third 6) (t:=1974) (by decide +kernel)).ge
    all_goals
      apply (show ∀ j, 9999 < 2*j → 5000 ≤ j by omega) _
      apply third_large (by decide) (by decide +kernel)
  · have hit := third_large (m:=m) (by omega) (tabT (by omega) hi)
    have eq : thirdLower m=50000 := by simp [thirdLower,small,show m≠2 by omega,show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]
    rw [eq]; omega

theorem sum_bound (tabL : ∀ {j : ℕ}, 36 ≤ j → j < 512 → ThabitCoefficientPeriods.certify 3 j 100000 = true)
    (tabT : ∀ {j : ℕ}, 10 ≤ j → j < 512 → ThabitCoefficientPeriods.certify 9 (2*j-1) 100000 = true) {U : ℕ} (large : 512 ≤ U) :
    (12620:ℚ)/15180 + (∑ m ∈ Ico 6 U, (3:ℚ)/period m) + 1/thirdPeriod 2 + (∑ m ∈ Ico 4 U, (1:ℚ)/thirdPeriod m) < 199/200 := by
  apply ThabitMixedSeedBudget.bound large (fun _ => linear_bound tabL) (fun _ => third_bound tabT)
  · exact (ThabitThirdResidueClass.order_of_test (d:=third 2) (t:=35) (by decide +kernel)).ge
  · intro m hm; exact ThabitPeriodBound.period_lower_bound (by omega) (ThabitEarlierDivisors.period_pos (by omega)) (linear_return m)
  · exact fun _ h => ThabitThirdSeedPeriods.tail_period h

#print axioms sum_bound
end ThabitMixedSeedPeriodBounds
