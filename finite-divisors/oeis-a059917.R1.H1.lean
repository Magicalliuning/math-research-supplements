import OMAReductions.R_oeis_a059917_R1

-- Proper divisors for the five finite terms of A059917.
-- The divisor 134382593 for n = 9 is listed in FactorDB's factorization of (3^512 + 1)/2.
private theorem composite_of_remainder {N d : ℕ} (hd : 1 < d) (hlt : d < N)
    (hrem : N % d = 0) : ¬ N.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hrem) with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n hn hlo
  interval_cases n
  · exact composite_of_remainder (d := 257) (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_remainder (d := 12289) (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_remainder (d := 134382593) (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_remainder (d := 59393) (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_remainder (d := 790529) (by decide) (by decide +kernel) (by decide +kernel)
