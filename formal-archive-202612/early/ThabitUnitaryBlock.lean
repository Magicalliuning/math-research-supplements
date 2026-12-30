import ThabitEligibleDivisor
import Mathlib.Data.Nat.Totient

/-! Preserving the exact powers of a finite collection of prime divisors on progressions. -/
namespace ThabitUnitaryBlock

/-- A divisor coprime to its cofactor is preserved by congruence modulo its square. -/
theorem preserve {A u v : ℕ} (cop : A.Coprime u) (le : A*u≤v)
    (same : v ≡ A*u [MOD A^2]) : ∃ w, v=A*w ∧ A.Coprime w := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp same.symm
  refine ⟨u+A*t,?_,?_⟩
  · calc v = A*u+(v-A*u) := by omega
         _ = A*(u+A*t) := by rw [ht]; ring
  · change A.gcd (u+A*t)=1; simpa using cop.gcd_eq_one

/-- The period for a previously fixed divisor and its new prime power is coprime
to the seed exponent. This permits a further application of Dirichlet's theorem. -/
theorem admissible_period {p A d j : ℕ} (hp : p.Prime) (hd : d.Prime)
    (posA : 0 < A) (size : A < p) (ne : p≠d) (eligible : ¬p ∣ d-1) (jpos : 0<j) :
    p.Coprime ((A*A.totient)*(d^(2*j)).totient) := by
  have cp (a : ℕ) (ha : 0<a) (bound : a < p) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt bound) (Nat.le_of_dvd ha h))
  have pA := cp A posA size
  have pφ := cp A.totient (Nat.totient_pos.mpr posA) ((Nat.totient_le A).trans_lt size)
  have pD : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hd).mp h))
  rw [Nat.totient_prime_pow hd (by omega : 0<2*j)]
  exact (pA.mul_right pφ).mul_right ((pD.pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr eligible))

#print axioms preserve
#print axioms admissible_period
end ThabitUnitaryBlock
