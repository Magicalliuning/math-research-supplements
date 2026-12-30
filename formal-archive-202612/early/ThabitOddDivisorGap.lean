import ThabitQuadraticLossCriterion
import ThabitPrefix159039

/-! A gap for the largest odd divisor of the divisor sum of the Thābit product. -/
namespace ThabitOddDivisorGap
open ArithmeticFunction
open ThabitRoughComposite (tripleAt)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)

def oddPart (x : ℕ) := x / 2 ^ padicValNat 2 x

private theorem split {x : ℕ} (hx : 0 < x) : 2 ^ padicValNat 2 x * oddPart x = x := by
  exact Nat.mul_div_cancel' ((padicValNat_dvd_iff_le hx.ne').mpr le_rfl)

private theorem min_sum {x : ℕ} (hx : 1 < x) : x + 1 ≤ sigma 1 x := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ d ∈ x.properDivisors, d := Finset.single_le_sum (f := id)
    (fun d _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hx)
  omega

private theorem sigma_bounds {n : ℕ} (hn : 7 < n) :
    81 * 2^(4*n-2) ≤ sigma 1 (product n) ∧ (Triple n → sigma 1 (product n) = 81 * 2^(4*n-2)) := by
  let p := tripleAt n 0
  let q := tripleAt n 1
  let r := tripleAt n 2
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  have mult : sigma 1 (product n) = sigma 1 p * sigma 1 q * sigma 1 r := by
    change sigma 1 ((p*q)*r) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr), isMultiplicative_sigma.map_mul_of_coprime pq]
  have ep := Nat.two_pow_pos (n-1)
  have eq := Nat.two_pow_pos n
  have er := Nat.two_pow_pos (2*n-1)
  have shape : (p+1)*(q+1)*(r+1) = 81 * 2^(4*n-2) := by
    change (3*2^(n-1)-1+1)*(3*2^n-1+1)*(9*2^(2*n-1)-1+1) = _
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
      show 4*n-2 = (n-1+n)+(2*n-1) by omega, pow_add, pow_add]; ring
  rw [mult, ←shape]
  constructor
  · apply Nat.mul_le_mul (Nat.mul_le_mul (min_sum (x:=p) ?_) (min_sum (x:=q) ?_)) (min_sum (x:=r) ?_)
    · change 1 < 3*2^(n-1)-1; omega
    · change 1 < 3*2^n-1; omega
    · change 1 < 9*2^(2*n-1)-1; omega
  · rintro ⟨a,b,c⟩
    rw [ThabitDyadicProducts.sigma_prime (p:=p) a, ThabitDyadicProducts.sigma_prime (p:=q) b,
      ThabitDyadicProducts.sigma_prime (p:=r) c]

/-- For composite triples the odd part grows, uniformly in the loss parameter. -/
theorem gap {n H : ℕ} (large : ThabitQuadraticLossCriterion.threshold H+1<n) :
    (Triple n → oddPart (sigma 1 (product n))=81) ∧
    (¬Triple n → 81 * 2^(H+1) ≤ oddPart (sigma 1 (product n))) := by
  have low : 7 < n := by unfold ThabitQuadraticLossCriterion.threshold at large; nlinarith
  obtain ⟨sz,prime⟩ := sigma_bounds low
  let s := sigma 1 (product n)
  let v := padicValNat 2 s
  have spos : 0<s := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) sz
  have fac : 2^v * oddPart s = s := split spos
  constructor
  · intro h
    rw [oddPart, prime h, padicValNat.mul (by decide) (Nat.two_pow_pos _).ne', padicValNat.prime_pow]
    have z : padicValNat 2 81 = 0 := by decide +kernel
    rw [z,zero_add,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · intro h
    have deficit := mt (ThabitQuadraticLossCriterion.triple large).mpr h
    change ¬ 4*n-2 ≤ v+H at deficit
    have exp : 2^(v+(H+1)) ≤ (2:ℕ)^(4*n-2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at exp
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos v)
    calc
      2^v*(81*2^(H+1)) = 81*(2^v*2^(H+1)) := by ring
      _ ≤ 81*2^(4*n-2) := Nat.mul_le_mul_left 81 exp
      _ ≤ s := sz
      _ = 2^v*oddPart s := fac.symm

/-- The odd part equals 81 or exceeds 3^60 throughout the remaining search. -/
theorem pointwise {n : ℕ} (hn : 159039<n) : Triple n ↔ oddPart (sigma 1 (product n)) ≤ 3^60 := by
  have hi : ThabitQuadraticLossCriterion.threshold 88+1<n := by norm_num [ThabitQuadraticLossCriterion.threshold]; omega
  obtain ⟨prime,comp⟩ := gap hi
  constructor
  · intro h; rw [prime h]; decide +kernel
  · intro h; by_contra hc
    have bound := comp hc
    have strict : 3^60 < 81*2^(88+1) := by decide +kernel
    omega

theorem existence_iff : (∃ n > 7, Triple n) ↔ ∃ n > 159039, oddPart (sigma 1 (product n)) ≤ 3^60 := by
  constructor
  · rintro ⟨n,lo,h⟩
    have hi := ThabitPrefix159039.witness_gt_159039 lo h
    exact ⟨n,hi,(pointwise hi).mp h⟩
  · rintro ⟨n,hi,h⟩; exact ⟨n,by omega,(pointwise hi).mpr h⟩

#print axioms gap
#print axioms pointwise
#print axioms existence_iff
end ThabitOddDivisorGap
