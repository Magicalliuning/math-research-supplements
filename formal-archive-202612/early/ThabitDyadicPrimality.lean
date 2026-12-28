import ThabitMersenneDivisors
import ThabitDyadicProducts
import ThabitProductPrimeFactors

/-! For the coefficients 3 and 9, the full power of two from `x+1` divides the divisor
sum of `x` exactly at primes when the exponent is at least five. -/
namespace ThabitDyadicPrimality
open ArithmeticFunction
open ThabitDyadicSigma (part sigmaPart)
open ThabitDyadicProducts (Allowed)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)

private theorem mersenne {a e p t : ℕ} (coef : a=3 ∨ a=9) (pp : p.Prime) (hm : p+1=2^t)
    (dv : p ∣ a*2^e-1) : p=7 := by
  have two := pp.two_le
  have ht : 2 ≤ t := by by_contra! h; interval_cases t <;> norm_num at hm <;> omega
  have eq : p=2^t-1 := by omega
  rw [eq] at dv
  rcases coef with rfl|rfl
  · have dj := ((ThabitMersenneDivisors.iff_dvd ht 1 e).mp dv).2
    have := Nat.le_of_dvd (by decide : 0<1) dj; omega
  · have dj := ((ThabitMersenneDivisors.iff_dvd ht 3 e).mp dv).2
    have eqt := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dj
    rw [show t=3 by omega] at hm; omega

/-- Odd divisor sums multiplied by a single factor of seven give at most four extra powers of two. -/
private theorem seven_case {e x m : ℕ} (he : 5 ≤ e) (xe : 2^e ∣ x+1) (eq : x=7*m)
    (mult : 2^e ∣ 8*(m+1)) : False := by
  have d1 : 32 ∣ x+1 := (Nat.pow_dvd_pow 2 he).trans xe
  have d2 : 32 ∣ 8*(m+1) := (Nat.pow_dvd_pow 2 he).trans mult
  omega

theorem prime_iff {a e : ℕ} (coef : a=3 ∨ a=9) (he : 5 ≤ e) :
    (a*2^e-1).Prime ↔ 2^e ∣ sigma 1 (a*2^e-1) := by
  let x := a*2^e-1
  have ep := Nat.two_pow_pos e
  have ap : 0<a := by omega
  have xp : x+1=a*2^e := Nat.sub_add_cancel (Nat.mul_pos ap ep)
  have xe : 2^e ∣ x+1 := by rw [xp]; exact dvd_mul_left ..
  have mod3 : x%3=2 := by rcases coef with h|h <;> rw [h] at xp <;> omega
  have even : 2 ∣ x+1 := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ e)).trans xe
  have xbig : 1 < x := by omega
  change x.Prime ↔ 2^e ∣ sigma 1 x
  constructor
  · intro pp; simpa only [ThabitDyadicProducts.sigma_prime pp] using xe
  intro test
  have nonzero := (sigma_pos_iff.mpr (by omega : 0 < x) : 0 < sigma 1 x).ne'
  have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ((padicValNat_dvd_iff_le nonzero).mp test)
  change 2^e ≤ sigmaPart x at le
  have bound : x<9*sigmaPart x := by rcases coef with h|h <;> rw [h] at xp <;> omega
  obtain ⟨k,m,not7,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : x ≠ 0) 7 (by decide)
  have rem7 : (7:ℕ)^k ≡ 1 [MOD 3] := by simpa using (show (7:ℕ) ≡ 1 [MOD 3] by decide).pow k
  have mm : m % 3=2 := by rw [fac,Nat.mul_mod,show 7^k%3=1 from rem7,one_mul,Nat.mod_mod] at mod3; exact mod3
  have mbig : 1 < m := by omega
  have mp : m ∣ x := fac ▸ dvd_mul_left ..
  have ok : Allowed m := by
    intro p pp dv
    have px := dv.trans mp
    have p2 := pp.two_le
    have five : 5 ≤ p := by
      by_contra! h; interval_cases p
      · omega
      · omega
      · norm_num at pp
    refine ⟨five,fun t h => not7 ?_⟩
    have pr := mersenne coef pp h px
    exact pr ▸ dv
  have ⟨base,_,composite⟩ := ThabitDyadicProducts.bounds m mbig ok
  have pm : 0 < m := by omega
  have cop : (7^k).Coprime m := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr not7).pow_left k
  have mult := ThabitDyadicSigma.sigmaPart_mul (pow_pos (by decide : 0<(7:ℕ)) k) pm cop
  rw [fac,mult] at bound
  have small : k ≤ 1 := by
    by_contra! many
    have loss := ThabitDyadicSigma.repeated (p:=7) (by decide) (by decide) (by decide) (by omega : 2 ≤ k)
    have scaled := Nat.mul_le_mul_left (sigmaPart (7^k)) (show sigmaPart m ≤ m by omega)
    have no : 7^k*m<9*(sigmaPart (7^k)*m) := lt_of_lt_of_le bound (Nat.mul_le_mul_left 9 scaled)
    have weak : 9*sigmaPart (7^k) ≤ 7^k := by omega
    have contra := Nat.mul_le_mul_right m weak
    rw [Nat.mul_assoc] at contra
    exact (not_lt_of_ge contra) no
  have q1 : sigmaPart 1=1 := by decide +kernel
  have q7 : sigmaPart 7=8 := by decide +kernel
  have primeM : m.Prime := by
    by_contra no
    have loss := composite mm no
    interval_cases k <;> simp only [pow_zero,pow_one,q1,q7,one_mul] at bound <;> omega
  interval_cases k
  · simp only [pow_zero,one_mul] at fac; exact fac ▸ primeM
  · simp only [pow_one] at fac cop
    exfalso; apply seven_case he xe fac
    rw [fac,isMultiplicative_sigma.map_mul_of_coprime cop,ThabitDyadicProducts.sigma_prime primeM,
      ThabitDyadicProducts.sigma_prime (by decide : Nat.Prime 7)] at test
    exact test

#print axioms prime_iff
end ThabitDyadicPrimality
