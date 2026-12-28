import ThabitCofactorGap

/-! Effective bounds for extracting a repeated prime and for the total divisor sum. -/
namespace ThabitQuantitativeCost
open ArithmeticFunction
open ThabitDyadicSigma (sigmaPart)

/-- The abundance of a positive integer is at most two per distinct prime. -/
theorem sigma_bound {s : ℕ} (hs : 0 < s) : sigma 1 s ≤ 2^s.primeFactors.card*s := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k pp kp =>
    rw [Nat.primeFactors_pow p kp.ne',pp.primeFactors,Finset.card_singleton,pow_one]
    have geom : (sigma 1 (p^k))*(p-1)=p^(k+1)-1 := by rw [sigma_one_apply_prime_pow pp,geom_sum_mul_of_one_le pp.one_lt.le]
    have pos : 0 < p-1 := by have := pp.two_le; omega
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [geom,pow_succ]; have h := Nat.mul_le_mul_left (p^k) (show p ≤ 2*(p-1) by have := pp.two_le; omega)
    nlinarith only [h,Nat.sub_le (p^k*p) 1]
  | coprime a b ha hb cop ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,cop.primeFactors_mul,
      Finset.card_union_of_disjoint cop.disjoint_primeFactors,pow_add]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (ia (by omega)) (ib (by omega))

def repeatedLimit (C : ℕ) := (4*C*(16*C+1))^2

private theorem triangular (k : ℕ) : k*(k+1) ≤ 2*2^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 2
    · interval_cases k <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      have prev := ih j (by omega)
      rw [pow_succ]; nlinarith only [prev,Nat.mul_le_mul_right (j+1) (show 2 ≤ j by omega)]

/-- A full prime power is bounded in size independently of the prime whenever its multiplicity exceeds one. -/
theorem prime_power {x p k t c C : ℕ} (pp : p.Prime) (odd : Odd p) (kp : 0 < k)
    (tp : 0 < t) (cop : (p^k).Coprime t) (fac : x=p^k*t) (st : sigmaPart t ≤ 2*t)
    (near : x < c*sigmaPart x) (limit : c ≤ C) : p^k ≤ max p (repeatedLimit C) := by
  by_cases one : k=1
  · rw [one,pow_one]; exact le_max_left ..
  have pk : sigmaPart (p^k) ≤ (p+1)*(k+1) := by
    rcases Nat.even_or_odd k with even|oddK
    · rw [ThabitDyadicSigma.even_exponent pp odd even]; exact Nat.mul_pos (by omega) (by omega)
    · have eq := ThabitDyadicSigma.odd_exponent pp odd oddK
      have lim := Nat.mul_le_mul (ThabitDyadicSigma.part_le (by omega : 0 < p+1)) (ThabitDyadicSigma.part_le (by omega : 0 < k+1)); omega
  rw [fac,ThabitDyadicSigma.sigmaPart_mul (pow_pos pp.pos _) tp cop] at near
  have lhs := near.trans_le (Nat.mul_le_mul limit (Nat.mul_le_mul pk st))
  have small : p^k < 2*C*((p+1)*(k+1)) := Nat.lt_of_mul_lt_mul_right (show p^k*t < (2*C*((p+1)*(k+1)))*t by nlinarith only [lhs])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  have half : p^j < 4*C*(j+1+1) := by
    apply Nat.lt_of_mul_lt_mul_right (show p^j*p < (4*C*(j+1+1))*p by
      rw [pow_succ] at small
      have lim := Nat.mul_le_mul_left (2*C*(j+1+1)) (show p+1 ≤ 2*p by have := pp.two_le; omega)
      nlinarith only [small,lim])
  have hpow := (Nat.pow_le_pow_left pp.two_le j).trans half.le
  have tri := triangular (j+1)
  rw [pow_succ 2 j] at tri
  have exp : j+1 ≤ 16*C := Nat.le_of_mul_le_mul_right (show (j+1)*(j+1+1) ≤ 16*C*(j+1+1) by nlinarith only [tri,hpow]) (by omega : 0 < j+1+1)
  have base : p ≤ p^j := Nat.le_self_pow (by omega) p
  have top := Nat.mul_le_mul_left (4*C) (show j+1+1 ≤ 16*C+1 by omega)
  have full := Nat.mul_le_mul (half.le.trans top) (base.trans (half.le.trans top))
  rw [pow_succ]; exact le_trans (by simpa only [repeatedLimit,pow_two] using full : p^j*p ≤ repeatedLimit C) (le_max_right ..)

#print axioms sigma_bound
#print axioms prime_power
end ThabitQuantitativeCost
