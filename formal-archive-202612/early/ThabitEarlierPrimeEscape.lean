import FormalConjectures.Wikipedia.ThabitNumber

/-! A concrete obstruction to proving nonexistence using only prime divisors
of strictly earlier Thabit numbers. -/

namespace ThabitEarlierPrimeEscape

open ThabitNumber (thabitNumber)

private def r (n : ℕ) : ℕ := 9 * 2 ^ (2*n-1) - 1

/-- At exponent forty all three targets are composite and none has any prime
factor in common with a Thabit number from indices one through thirty-eight. -/
theorem at_forty :
    ¬ (thabitNumber 39).Prime ∧ ¬ (thabitNumber 40).Prime ∧ ¬ (r 40).Prime ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 38 →
      (thabitNumber m).Coprime (thabitNumber 39 * thabitNumber 40 * r 40) := by
  have cop : ∀ j : Fin 38,
      (thabitNumber (j.val+1)).Coprime (thabitNumber 39 * thabitNumber 40 * r 40) := by
    decide +kernel
  refine ⟨Nat.not_prime_of_dvd_of_lt (m:=577) (by decide +kernel) (by decide) (by decide +kernel),
    Nat.not_prime_of_dvd_of_lt (m:=144899) (by decide +kernel) (by decide) (by decide +kernel),
    Nat.not_prime_of_dvd_of_lt (m:=351151) (by decide +kernel) (by decide) (by decide +kernel), ?_⟩
  intro m hm hmax
  simpa only [show m-1+1=m by omega] using cop ⟨m-1, by omega⟩

#print axioms at_forty
end ThabitEarlierPrimeEscape
