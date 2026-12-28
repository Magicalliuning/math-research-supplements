import ThabitDyadicPrimality

/-! One divisibility condition on the divisor sum of the product tests the entire Thābit triple. -/
namespace ThabitTripleDyadic
open ArithmeticFunction
open ThabitRoughComposite (tripleAt)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)

private theorem val_bound {a e : ℕ} (coef : a=3 ∨ a=9) (he : 5 ≤ e) :
    let x := a*2^e-1
    padicValNat 2 (sigma 1 x) ≤ e ∧ (x.Prime ↔ padicValNat 2 (sigma 1 x)=e) := by
  let x := a*2^e-1
  change padicValNat 2 (sigma 1 x) ≤ e ∧ (x.Prime ↔ padicValNat 2 (sigma 1 x)=e)
  have ep := Nat.two_pow_pos e
  have big : 0<x := by dsimp [x]; rcases coef with h|h <;> rw [h] <;> omega
  have pos := (sigma_pos_iff.mpr big : 0 < sigma 1 x).ne'
  have test : x.Prime ↔ e ≤ padicValNat 2 (sigma 1 x) := (ThabitDyadicPrimality.prime_iff coef he).trans (padicValNat_dvd_iff_le pos)
  by_cases prime : x.Prime
  · have eq : sigma 1 x=a*2^e := by rw [ThabitDyadicProducts.sigma_prime prime]; exact Nat.sub_add_cancel (Nat.mul_pos (by omega) ep)
    have av : padicValNat 2 a=0 := by rcases coef with h|h <;> rw [h] <;> decide +kernel
    rw [eq,padicValNat.mul (by omega) ep.ne', padicValNat.prime_pow,av,zero_add]
    simp [prime]
  · have lt : padicValNat 2 (sigma 1 x)<e := Nat.lt_of_not_ge (mt test.mpr prime)
    exact ⟨lt.le,⟨fun hp => False.elim (prime hp),fun eq => False.elim (lt.ne eq)⟩⟩

/-- Any loss of two-adic valuation in one composite entry cannot be offset by another entry. -/
theorem triple_iff {n : ℕ} (hn : 7<n) : Triple n ↔ 2^(4*n-2) ∣ sigma 1 (product n) := by
  let p := tripleAt n 0
  let q := tripleAt n 1
  let r := tripleAt n 2
  have ⟨p1,p2⟩ := val_bound (a:=3) (Or.inl rfl) (by omega : 5 ≤ n-1)
  have ⟨q1,q2⟩ := val_bound (a:=3) (Or.inl rfl) (by omega : 5 ≤ n)
  have ⟨r1,r2⟩ := val_bound (a:=9) (Or.inr rfl) (by omega : 5 ≤ 2*n-1)
  change padicValNat 2 (sigma 1 p) ≤ n-1 at p1
  change padicValNat 2 (sigma 1 q) ≤ n at q1
  change padicValNat 2 (sigma 1 r) ≤ 2*n-1 at r1
  change p.Prime ↔ padicValNat 2 (sigma 1 p)=n-1 at p2
  change q.Prime ↔ padicValNat 2 (sigma 1 q)=n at q2
  change r.Prime ↔ padicValNat 2 (sigma 1 r)=2*n-1 at r2
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  have pos (i : Fin 3) : 0 < sigma 1 (tripleAt n i) := sigma_pos_iff.mpr (ThabitPrimeIndexTransport.properties hn i).1
  have pp : 0 < sigma 1 p := pos 0
  have qp : 0 < sigma 1 q := pos 1
  have rp : 0 < sigma 1 r := pos 2
  have mp := Nat.mul_pos pp qp
  have sp := Nat.mul_pos mp rp
  change (p.Prime ∧ q.Prime ∧ r.Prime) ↔ 2^(4*n-2) ∣ sigma 1 (p*q*r)
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq,
      padicValNat_dvd_iff_le sp.ne',padicValNat.mul mp.ne' rp.ne',padicValNat.mul pp.ne' qp.ne',p2,q2,r2]
  omega

theorem existence_iff :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
      (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 7, 2^(4*n-2) ∣ sigma 1 (product n) := by
  constructor
  · rintro ⟨n,hn,hp⟩; exact ⟨n,hn,(triple_iff hn).mp hp⟩
  · rintro ⟨n,hn,hd⟩; exact ⟨n,hn,(triple_iff hn).mpr hd⟩

#print axioms existence_iff
#print axioms triple_iff
end ThabitTripleDyadic
