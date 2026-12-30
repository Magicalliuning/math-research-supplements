import ThabitRoughSigmaGap

/-! A bounded loss in the two-adic divisor sum can only occur at a prime triple
or at an exponent with a bounded prime factor. -/
namespace ThabitRoughThreshold
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)

private theorem local_upper {a e : ℕ} (coef : a=3 ∨ a=9) (exp : 5 ≤ e) :
    padicValNat 2 (sigma 1 (a*2^e-1)) ≤ e := by
  let x := a*2^e-1
  have ap : 0 < a := by omega
  have eq : x+1=a*2^e := Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))
  have xp : 0 < x := by have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  change padicValNat 2 (sigma 1 x) ≤ e
  by_contra! hi
  have dvd := (padicValNat_dvd_iff_le (sigma_pos_iff.mpr xp : 0 < sigma 1 x).ne').mpr hi.le
  have prime := (ThabitDyadicPrimality.prime_iff coef exp).mpr dvd
  have vz : padicValNat 2 a=0 := by rcases coef with h|h <;> rw [h] <;> decide +kernel
  rw [ThabitDyadicProducts.sigma_prime prime,eq,padicValNat.mul ap.ne' (Nat.two_pow_pos e).ne',vz,padicValNat.prime_pow] at hi
  omega

/-- The cutoff is independent of the exponent. -/
def cutoff (H : ℕ) := (9*2^H+1)*(H+6)

/-- At every exponent beyond the loss allowance and passing the stated small-prime sieve,
a valuation within `H` of the prime value is equivalent to primality of all three entries. -/
theorem triple_iff {H n : ℕ} (hn : 7 < n) (hl : H < n)
    (rough : ∀ p, p.Prime → p∣product n → cutoff H < p) :
    Triple n ↔ 4*n-2 ≤ padicValNat 2 (sigma 1 (product n))+H := by
  let v (i : Fin 3) := padicValNat 2 (sigma 1 (tripleAt n i))
  have pos (i : Fin 3) : 0 < sigma 1 (tripleAt n i) := sigma_pos_iff.mpr (ThabitPrimeIndexTransport.properties hn i).1
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  have sum : padicValNat 2 (sigma 1 (product n))=v 0+v 1+v 2 := by
    change padicValNat 2 (sigma 1 ((tripleAt n 0*tripleAt n 1)*tripleAt n 2))=_
    rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq,
      padicValNat.mul (Nat.mul_pos (pos 0) (pos 1)).ne' (pos 2).ne',padicValNat.mul (pos 0).ne' (pos 1).ne']
  have sp : 0 < sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos
    (ThabitPrimeIndexTransport.properties hn 0).1 (ThabitPrimeIndexTransport.properties hn 1).1) (ThabitPrimeIndexTransport.properties hn 2).1)
  constructor
  · intro t; have h := (padicValNat_dvd_iff_le sp.ne').mp ((ThabitTripleDyadic.triple_iff hn).mp t); omega
  intro high
  have seven : 7 ≤ cutoff H := by
    have h := Nat.mul_le_mul (show 2 ≤ 9*2^H+1 by have := Nat.two_pow_pos H; omega) (show 4 ≤ H+6 by omega)
    exact le_trans (by decide : 7 ≤ 2*4) h
  have card := ThabitValuationDeficit.valuation_card hn (fun p pp dv => seven.trans_lt (rough p pp dv))
  have total := ThabitProductPrimeFactors.distinct_factor_count hn
  have cdom (i : Fin 3) : (tripleAt n i).primeFactors.card ≤ H+6 := by
    have split : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rcases split with rfl|rfl|rfl <;> omega
  have force {a e : ℕ} (i : Fin 3) (coef : 0 < a ∧ a ≤ 9) (he : H ≤ e) (id : tripleAt n i=a*2^e-1)
      (near : e ≤ v i+H) (large : 1 < tripleAt n i) : (tripleAt n i).Prime := by
    have eplus : tripleAt n i+1=a*2^H*2^(e-H) := by
      rw [id,Nat.sub_add_cancel (Nat.mul_pos coef.1 (Nat.two_pow_pos e)),Nat.mul_assoc,←pow_add,show H+(e-H)=e by omega]
    have hit : 2^(e-H)∣sigma 1 (tripleAt n i) := (padicValNat_dvd_iff_le (pos i).ne').mpr (show e-H ≤ v i by omega)
    apply ThabitRoughSigmaGap.prime_of_common_divisor large eplus hit
    intro p pp dv
    apply lt_of_le_of_lt _ (rough p pp (ThabitPrimeIndexTransport.product_dvd i dv))
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right _ coef.2) 1) (cdom i)
  have v0 : v 0 ≤ n-1 := local_upper (a:=3) (Or.inl rfl) (by omega : 5 ≤ n-1)
  have v1 : v 1 ≤ n := local_upper (a:=3) (Or.inl rfl) (by omega : 5 ≤ n)
  have v2 : v 2 ≤ 2*n-1 := local_upper (a:=9) (Or.inr rfl) (by omega : 5 ≤ 2*n-1)
  have big {a e : ℕ} (ha : 3 ≤ a) : 1 < a*2^e-1 := by have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  exact ⟨force 0 (a:=3) (e:=n-1) (by decide) (by omega) rfl (by omega) (big (by decide : 3 ≤ 3)),
    force 1 (a:=3) (e:=n) (by decide) (by omega) rfl (by omega) (big (by decide : 3 ≤ 3)),
    force 2 (a:=9) (e:=2*n-1) (by decide) (by omega) rfl (by omega) (big (by decide : 3 ≤ 9))⟩

#print axioms triple_iff
end ThabitRoughThreshold
