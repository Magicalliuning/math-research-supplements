import ThabitOddCoefficientDivisor

/-! Sum the dyadic widths of proper divisors with weights given by the bit lengths
of the odd parts of `p+1`. The bound on the exponent is quadratic in their total weight. -/
namespace ThabitWeightedDivisors

private theorem normalized {a e u t p L s : ℕ} (form : a=3 ∨ a=9 ∧ Odd e)
    (odd : Odd u) (ut : p+1=u*2^t) (proper : p<a*2^e-1) (div : p∣a*2^e-1)
    (le : u≤2^L) (es : e ≤ s*s) : t ≤ (L+6)*(2*(s+1)) := by
  by_cases small : t ≤ s
  · have x := Nat.le_mul_of_pos_left (2*(s+1)) (show 0<L+6 by omega); omega
  · have upper : e < (s+1)*t := by
      have h := Nat.mul_le_mul_right s (show s≤t by omega)
      nlinarith only [es,h,show 0<t by omega]
    have q : e/t ≤ s := by have := (Nat.div_lt_iff_lt_mul (show 0<t by omega)).mpr upper; omega
    have b := ThabitOddCoefficientDivisor.width form odd ut proper div le
    have lim := Nat.mul_le_mul_left L (Nat.add_le_add_right q 1)
    nlinarith only [b,lim]

/-- A simultaneous inequality for any finite collection of proper divisors.
The budget `B` is the sum of their odd-cofactor bit bounds with six units per divisor. -/
theorem sum_width {a e B : ℕ} (s : Finset ℕ) (t u L : ℕ → ℕ)
    (form : a=3 ∨ a=9 ∧ Odd e)
    (divs : ∀ p∈s, Odd (u p) ∧ p+1=u p*2^(t p) ∧ p<a*2^e-1 ∧ p∣a*2^e-1 ∧ u p≤2^(L p))
    (budget : ∑ p∈s, (L p+6) ≤ B) : ∑ p∈s, t p ≤ B*(2*(e.sqrt+2)) := by
  have es : e ≤ (e.sqrt+1)*(e.sqrt+1) := (Nat.lt_succ_sqrt e).le
  calc ∑ p∈s, t p ≤ ∑ p∈s, (L p+6)*(2*(e.sqrt+2)) := by
         apply Finset.sum_le_sum
         intro p hp
         obtain ⟨odd,shape,proper,div,le⟩ := divs p hp
         exact normalized form odd shape proper div le es
       _ = (∑ p∈s, (L p+6))*(2*(e.sqrt+2)) := (Finset.sum_mul ..).symm
       _ ≤ B*(2*(e.sqrt+2)) := Nat.mul_le_mul_right _ budget

/-- If the accumulated widths miss the exponent by at most `D`, then the
exponent has a quadratic upper bound in the total weight and that loss. -/
theorem exponent_bound {a e B D : ℕ} (s : Finset ℕ) (t u L : ℕ → ℕ)
    (form : a=3 ∨ a=9 ∧ Odd e)
    (divs : ∀ p∈s, Odd (u p) ∧ p+1=u p*2^(t p) ∧ p<a*2^e-1 ∧ p∣a*2^e-1 ∧ u p≤2^(L p))
    (budget : ∑ p∈s, (L p+6) ≤ B) (near : e ≤ (∑ p∈s, t p)+D) : e < (2*B+D+4)^2 := by
  have b := sum_width s t u L form divs budget
  have low := Nat.sqrt_le e
  have jbound : e.sqrt ≤ 2*B+D+3 := by
    by_contra! hlarge
    have mult := Nat.mul_le_mul_right e.sqrt (show 2*B+D+4≤e.sqrt by omega)
    nlinarith only [mult,hlarge,b,near,low, Nat.zero_le (D*e.sqrt)]
  have hi := Nat.lt_succ_sqrt e
  calc e < (e.sqrt+1)^2 := by simpa [pow_two] using hi
       _ ≤ (2*B+D+4)^2 := Nat.pow_le_pow_left (by omega) 2

#print axioms sum_width
#print axioms exponent_bound
end ThabitWeightedDivisors
