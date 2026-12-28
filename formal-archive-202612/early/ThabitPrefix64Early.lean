import ThabitPrefix64StepsProof
import ThabitPrefix64FirstTwo

/-! Continuous exclusion from eight through 38,446. -/
namespace ThabitPrefix64Early
open ThabitNumber (thabitNumber)

/-- The first two exceptions to the divisor certificate also fail Fermat's test. -/
theorem witness_ge_38447 {n : ℕ} (hn : 7<n)
    (hp : (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) : 38447≤n := by
  by_contra! low
  have hit := ThabitPrefix64Steps.prefix_candidates hn (by omega) hp
  simp only [ThabitPrefix64Steps.remaining,ThabitPrefix64Replay.remaining,List.mem_cons,List.not_mem_nil,or_false] at hit
  have a : n ≠ 33967 := by rintro rfl; exact ThabitPrefix64FirstTwo.at_33967 hp.1
  have b : n ≠ 34276 := by rintro rfl; exact ThabitPrefix64FirstTwo.at_34276 hp.1
  omega

#print axioms witness_ge_38447
end ThabitPrefix64Early
