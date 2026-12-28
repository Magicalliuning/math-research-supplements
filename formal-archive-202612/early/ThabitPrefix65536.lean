import ThabitPrefix64StepsProof
import ThabitPrefix64Remainder

/-! The exact upstream triple has no exponent in the range from eight to 65,536. -/
namespace ThabitPrefix65536
open ThabitNumber (thabitNumber)

theorem witness_gt_65536 {n : ℕ} (hn : 7 < n)
    (hp : (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) :
    65536 < n := by
  by_contra! hu
  have mem := ThabitPrefix64Steps.prefix_candidates hn hu hp
  exact ThabitPrefix64Remainder.all_composite (by exact mem) hp.1

#print axioms witness_gt_65536
end ThabitPrefix65536
