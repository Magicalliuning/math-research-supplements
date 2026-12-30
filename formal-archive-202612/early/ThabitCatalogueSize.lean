import ThabitWitnessSize
import ThabitLargerPartner
import ThabitPrefix158178

/-! Lower size cutoff for both members of a further classical Thābit pair,
including a pair found by searching only for the larger member. -/
namespace ThabitCatalogueSize
open ThabitIntervalSieve (Triple)
open ThabitAmicableConverse (left right)

theorem sizes {n : ℕ} (hn : 7 < n) (hp : Triple n) :
    10^142850 ≤ left n ∧ left n < right n := by
  have lo := ThabitPrefix158178.witness_gt_158178 hn hp
  have base : 10^142850 ≤ ThabitWitnessSize.smaller 158179 := by decide +kernel
  exact ⟨base.trans (ThabitWitnessSize.monotone_smaller lo),(ThabitAmicableConverse.directional (by omega : 2 ≤ n)).2.2⟩

theorem database_bound {n a : ℕ} (hn : 7 < n) (lt : a < right n)
    (pair : IsAmicable a (right n)) : 10^142850 ≤ a := by
  have h := (ThabitLargerPartner.smaller_partner_iff (by omega : 2 ≤ n)).mp ⟨a,lt,pair⟩
  have can := (ThabitAmicableConverse.amicable_iff (by omega : 2 ≤ n)).mpr h
  rw [isAmicable_iff] at pair can
  have same : a=left n := by omega
  exact same ▸ (sizes hn h).1

#print axioms sizes
#print axioms database_bound
end ThabitCatalogueSize
