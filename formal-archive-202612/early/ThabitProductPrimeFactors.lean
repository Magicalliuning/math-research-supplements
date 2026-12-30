import ThabitNoProperPowers
import ThabitIntervalSieve

/-! Distinct prime divisors of the product in the Thābit existence problem. -/
namespace ThabitProductPrimeFactors
open ThabitRoughComposite (tripleAt)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)

/-- The identities `q=2*p+1` and `q*(q+2)=2*r+1` separate the prime factors. -/
theorem pairwise_coprime {n : ℕ} (hn : 7<n) :
    (tripleAt n 0).Coprime (tripleAt n 1) ∧ (tripleAt n 0).Coprime (tripleAt n 2) ∧
    (tripleAt n 1).Coprime (tripleAt n 2) := by
  let p := tripleAt n 0
  let q := tripleAt n 1
  let r := tripleAt n 2
  change p.Coprime q ∧ p.Coprime r ∧ q.Coprime r
  obtain ⟨hq,hr⟩ : q=2*p+1 ∧ r=2*p*(p+2)+1 := ThabitJointCertificate.thabit_values n hn
  refine ⟨by rw [hq]; simp [Nat.coprime_add_iff_right], ?_, ?_⟩
  · rw [hr,show 2*p*(p+2)=2*(p+2)*p by ring]; simp [Nat.coprime_add_iff_right]
  · apply Nat.coprime_of_dvd'
    intro d _ dq dr
    have e : q*(q+2)=2*r+1 := by rw [hq,hr]; ring
    have du := dvd_mul_of_dvd_left dq (q+2)
    have dv := dvd_mul_of_dvd_right dr 2
    rw [e] at du
    exact (Nat.dvd_add_iff_right dv).mpr du

private theorem card_add {a b : ℕ} (cop : a.Coprime b) :
    (a*b).primeFactors.card=a.primeFactors.card+b.primeFactors.card := by
  rw [cop.primeFactors_mul, Finset.card_union_of_disjoint cop.disjoint_primeFactors]

theorem distinct_factor_count {n : ℕ} (hn : 7<n) : (product n).primeFactors.card =
    (tripleAt n 0).primeFactors.card+(tripleAt n 1).primeFactors.card+(tripleAt n 2).primeFactors.card := by
  obtain ⟨pq,pr,qr⟩ := pairwise_coprime hn
  change ((tripleAt n 0*tripleAt n 1)*tripleAt n 2).primeFactors.card = _
  rw [card_add (pr.mul_left qr),card_add pq]

private theorem positive_count {n : ℕ} (i : Fin 3) :
    0<(tripleAt n i).primeFactors.card := by
  apply Finset.card_pos.mpr
  apply Nat.nonempty_primeFactors.mpr
  have big (a e : ℕ) (h : 3≤a) : 1<a*2^e-1 := by
    have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  fin_cases i
  · exact big 3 (n-1) (by decide)
  · exact big 3 n (by decide)
  · exact big 9 (2*n-1) (by decide)

/-- A witness is exactly an exponent whose product has three distinct prime divisors. -/
theorem triple_iff_three {n : ℕ} (hn : 7<n) : Triple n ↔ (product n).primeFactors.card=3 := by
  change ((tripleAt n 0).Prime ∧ (tripleAt n 1).Prime ∧ (tripleAt n 2).Prime) ↔ _
  rw [ThabitNoProperPowers.member_iff hn 0, ThabitNoProperPowers.member_iff hn 1,
      ThabitNoProperPowers.member_iff hn 2, distinct_factor_count hn]
  have := positive_count (n:=n) 0
  have := positive_count (n:=n) 1
  have := positive_count (n:=n) 2
  omega

#print axioms pairwise_coprime
#print axioms distinct_factor_count
#print axioms triple_iff_three
end ThabitProductPrimeFactors
