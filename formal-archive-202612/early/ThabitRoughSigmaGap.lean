import ThabitValuationDeficit

/-! A lower bound on prime factors turns near-maximal two-adic valuation into a primality test. -/
namespace ThabitRoughSigmaGap
open ArithmeticFunction

/-- The sum of the prime-power reciprocal bounds controls the relative sum of proper divisors. -/
theorem abundance {B m : ℕ} (hm : 0 < m) (rough : ∀ p, p.Prime → p∣m → B < p)
    (count : m.primeFactors.card ≤ B) :
    (B+1-m.primeFactors.card)*sigma 1 m ≤ (B+1)*m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
    have big := rough p hp (dvd_pow_self p hk.ne')
    rw [Nat.primeFactors_pow p hk.ne',hp.primeFactors,Finset.card_singleton,Nat.add_sub_cancel]
    have geom : (sigma 1 (p^k))*(p-1)=p^(k+1)-1 := by rw [sigma_one_apply_prime_pow hp,geom_sum_mul_of_one_le hp.one_lt.le]
    have pp := hp.pos
    have low : p^k ≤ sigma 1 (p^k) := by
      rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ]; omega
    have rem : (sigma 1 (p^k)-p^k)*(p-1) ≤ p^k := by
      rw [Nat.sub_mul,geom,pow_succ,Nat.mul_sub,Nat.mul_one]; omega
    have mul := Nat.mul_le_mul_left (sigma 1 (p^k)-p^k) (show B ≤ p-1 by omega)
    have h := Nat.sub_add_cancel low
    have eq := congrArg (B*·) h
    nlinarith only [mul.trans rem,eq]
  | coprime a b ha hb cop ia ib =>
    let u := a.primeFactors.card; let v := b.primeFactors.card
    have card : (a*b).primeFactors.card=u+v := by rw [cop.primeFactors_mul,Finset.card_union_of_disjoint cop.disjoint_primeFactors]
    rw [card] at count ⊢
    have la := ia (by omega) (fun p pp dv => rough p pp (dvd_mul_of_dvd_left dv b)) (show u ≤ B by omega)
    have lb := ib (by omega) (fun p pp dv => rough p pp (dvd_mul_of_dvd_right dv a)) (show v ≤ B by omega)
    change (B+1-u)*_ ≤ _ at la
    change (B+1-v)*_ ≤ _ at lb
    let w := B+1-(u+v)
    have decomp : B+1=w+(u+v) := by dsimp [w]; omega
    have algebra : (B+1)*w ≤ (B+1-u)*(B+1-v) := by
      rw [show B+1-u=w+v by omega,show B+1-v=w+u by omega,decomp]; nlinarith only [Nat.zero_le (u*v)]
    have full := (Nat.mul_le_mul_right (sigma 1 a*sigma 1 b) algebra).trans
      (show (B+1-u)*(B+1-v)*(sigma 1 a*sigma 1 b) ≤ (B+1)*((B+1)*(a*b)) by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul la lb)
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    exact Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc] using full) (by omega : 0 < B+1)

/-- If `x+1` and its divisor sum share a divisor of small cofactor `c`, a composite `x`
must have a prime factor no larger than `(c+1)ω(x)`. -/
theorem prime_of_common_divisor {x c d : ℕ} (big : 1 < x) (shape : x+1=c*d) (hit : d∣sigma 1 x)
    (rough : ∀ p, p.Prime → p∣x → (c+1)*x.primeFactors.card < p) : x.Prime := by
  let w := x.primeFactors.card
  let B := (c+1)*w
  have wle : w ≤ B := by dsimp [B]; rw [Nat.add_mul,one_mul]; omega
  have bound := abundance (by omega : 0 < x) rough wle
  have diff : B+1-w=c*w+1 := by dsimp [B]; rw [Nat.add_mul,one_mul]; omega
  change (B+1-w)*sigma 1 x ≤ (B+1)*x at bound
  rw [diff] at bound
  by_contra no
  have strict : x+1 < sigma 1 x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have one : 1 ≤ ∑ b ∈ x.properDivisors,b := Finset.single_le_sum (f:=id)
      (fun b _ => Nat.zero_le b) (Nat.one_mem_properDivisors_iff_one_lt.mpr big)
    have ne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp no
    omega
  obtain ⟨t,ht⟩ := hit
  have dp : 0 < d := by by_contra! h; simp [show d=0 by omega] at shape
  have more : c < t := Nat.lt_of_mul_lt_mul_left (by simpa only [shape,ht,mul_comm c d] using strict)
  have lo := Nat.mul_le_mul_left (c*w+1) (Nat.mul_le_mul_right d (show c+1 ≤ t by omega))
  rw [Nat.mul_comm t d,←ht] at lo
  have total := lo.trans bound
  dsimp [B] at total
  have scaled := congrArg (fun j : ℕ => ((c+1)*w+1)*j) shape
  nlinarith only [total,scaled,dp,Nat.zero_le c,Nat.zero_le w,Nat.zero_le (c*w)]

#print axioms abundance
#print axioms prime_of_common_divisor
end ThabitRoughSigmaGap
