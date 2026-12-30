import ThabitSquareRootLoss
import ThabitPrefix158178

/-! Apply the square-root loss bound to the independently checked initial interval. -/
namespace ThabitExistenceFortyOne
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)

theorem pointwise {n : ℕ} (hn : 158178<n) : Triple n ↔ 2^(4*n-41)∣sigma 1 (product n) := by
  have old : 7<n := by omega
  have lower : ThabitSquareRootLoss.threshold 39+1<n := by
    norm_num [ThabitSquareRootLoss.threshold]; omega
  have pos : 0<sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos
    (ThabitPrimeIndexTransport.properties old 0).1 (ThabitPrimeIndexTransport.properties old 1).1)
    (ThabitPrimeIndexTransport.properties old 2).1)
  rw [ThabitSquareRootLoss.triple lower,padicValNat_dvd_iff_le pos.ne']
  omega

/-- The exact existential target with the weaker divisor-sum threshold. -/
theorem existence_iff :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
      (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 158178, 2^(4*n-41)∣sigma 1 (product n) := by
  constructor
  · rintro ⟨n,lo,h⟩
    have hi := ThabitPrefix158178.witness_gt_158178 lo h
    exact ⟨n,hi,(pointwise hi).mp h⟩
  · rintro ⟨n,hi,h⟩
    exact ⟨n,by omega,(pointwise hi).mpr h⟩

#print axioms pointwise
#print axioms existence_iff
end ThabitExistenceFortyOne
