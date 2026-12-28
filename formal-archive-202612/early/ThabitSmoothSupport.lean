import ThabitSmoothDivisorSums

/-! A nonsmooth integer has a prime divisor exceeding three. -/
namespace ThabitSmoothSupport
open ThabitSmoothDivisorSums (Smooth)

theorem support (x : ℕ) : ¬Smooth x ↔ ∃ p, p.Prime ∧ 3<p ∧ p∣x := by
  constructor
  · contrapose!
    intro bound
    induction x using induction_on_primes with
    | zero => exact False.elim (by have h := bound 5 (by decide) (by decide); omega)
    | one => exact ⟨0,0,one_dvd _⟩
    | prime_mul q a prime ih =>
      have cap : q ≤ 3 := by by_contra! big; exact bound q prime big (dvd_mul_right ..)
      have lower := prime.two_le
      obtain ⟨i,j,h⟩ := ih (fun p pr big dv => bound p pr big (dvd_mul_of_dvd_right dv q))
      rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
      · refine ⟨i+1,j,?_⟩
        simpa only [pow_succ, Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using Nat.mul_dvd_mul_left 2 h
      · refine ⟨i,j+1,?_⟩
        simpa only [pow_succ, Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using Nat.mul_dvd_mul_left 3 h
  · rintro ⟨p,prime,lt,div⟩ ⟨a,b,h⟩
    rcases prime.dvd_mul.mp (div.trans h) with l|r
    · have := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow l); omega
    · have := Nat.le_of_dvd (by decide : 0<3) (prime.dvd_of_dvd_pow r); omega

#print axioms support
end ThabitSmoothSupport
