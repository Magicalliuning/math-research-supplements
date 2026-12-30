import Mathlib

/-! A return across a gap in the multiples of a prime.
The two inequalities use different times. The bound on entry uses the
previous term, while the exclusion of small divisors uses the next term. -/
namespace F02

/-- A second large departure forces the intervening entry to be a semiprime. -/
theorem return_prime {p k X u v : ℕ}
    (hp : p.Prime) (cap : ∀ q : ℕ, q.Prime → q ∣ u → q ≤ X) (cut : X * X ≤ p * (p * k))
    (gap : ¬ p ∣ u) (back : p ∣ v) (large : p * k < v)
    (adj : 1 < Nat.gcd v u)
    (before : ∀ q : ℕ, q.Prime → q ∣ u → v ≤ q * X)
    (after : ∀ d : ℕ, d.Prime → d ∣ v → p * d ≤ X → p * k < d * X) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ u ∧ k < q ∧ q ≤ X ∧ v = p * q := by
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd v u ≠ 1 by omega)
  have hu := hdiv.trans (Nat.gcd_dvd_right v u)
  have hv := hdiv.trans (Nat.gcd_dvd_left v u)
  have ne : q ≠ p := by rintro rfl; exact gap hu
  have both := ((Nat.coprime_primes hq hp).mpr ne).mul_dvd_of_dvd_of_dvd hv back
  obtain ⟨t, ht⟩ := both
  have tbound : p * t ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    rw [← mul_assoc, ← ht]
    exact before q hq hu
  have one : t = 1 := by
    by_contra nt
    obtain ⟨d, hd, hdt⟩ := Nat.exists_prime_and_dvd nt
    have tpos : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ht; omega)
    have hdp := (Nat.mul_le_mul_left p (Nat.le_of_dvd tpos hdt)).trans tbound
    have hdv : d ∣ v := ht.symm ▸ hdt.trans (dvd_mul_left t (q * p))
    have wrong := Nat.mul_lt_mul_of_pos_left (after d hd hdv hdp) hp.pos
    rw [← mul_assoc p d X] at wrong
    exact (cut.trans_lt wrong).not_ge (Nat.mul_le_mul_right X hdp)
  rw [one, mul_one, mul_comm] at ht
  rw [ht] at large
  exact ⟨q, hq, ne, hu, Nat.lt_of_mul_lt_mul_left large,
    cap q hq hu, ht⟩

end F02
#print axioms F02.return_prime
