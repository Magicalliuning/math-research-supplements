import ThabitPrimeIndices

/-! Selecting a fresh prime factor while retaining a coprime block of known factors. -/
namespace ThabitEligibleDivisor
open ThabitRoughComposite (tripleAt)

private theorem all_one {m p : ℕ} (pos : 0 < m)
    (h : ∀ d, d.Prime → d ∣ m → d ≡ 1 [MOD p]) : m ≡ 1 [MOD p] := by
  induction m using induction_on_primes with
  | zero => omega
  | one => rfl
  | prime_mul q y hq ih =>
    have lhs := h q hq (dvd_mul_right ..)
    have rhs := ih (Nat.pos_of_mul_pos_left pos) (fun d hd div => h d hd (dvd_mul_of_dvd_right div q))
    simpa using lhs.mul rhs

/-- At a prime exponent, a known coprime block can be removed. If it exceeds 17 but
is below the exponent, the quotient has a new prime divisor d with p not dividing d-1. -/
theorem fresh {p A u : ℕ} (hp : p.Prime) (low : 17 < A) (high : A < p)
    (i : Fin 3) (pos : 0<u) (cop : A.Coprime u) (eq : tripleAt p i=A*u) :
    ∃ d, d.Prime ∧ d ∣ tripleAt p i ∧ ¬d ∣ A ∧ ¬p ∣ d-1 := by
  have res := ThabitPrimeIndices.seed_residues hp (by omega) i
  have small : (![2,5,17] i : ℕ)≤17 := by fin_cases i <;> decide
  have different : ¬u≡1 [MOD p] := by
    intro one
    have same : A*u≡A [MOD p] := by simpa using one.mul_left A
    rw [eq] at res
    have := (same.symm.trans res).eq_of_lt_of_lt high (by omega)
    omega
  by_contra! none
  apply different; apply all_one pos
  intro d hd du
  have da : ¬d ∣ A := by intro div; exact hd.not_dvd_one (cop ▸ Nat.dvd_gcd div du)
  have dt : d ∣ tripleAt p i := by rw [eq]; exact dvd_mul_of_dvd_right du A
  exact ((Nat.modEq_iff_dvd' hd.pos).mpr (none d hd dt da)).symm

#print axioms fresh
end ThabitEligibleDivisor
