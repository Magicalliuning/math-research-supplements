import ThabitEndpoint5004095
import ThabitProductPrimeFactors
import ThabitDyadicProducts
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Simproc.Factors

/-! The new P−1 factor occurs to the first power. Its successor puts an explicit
odd prime other than 3 into the divisor sum at the boundary exponent. -/
namespace ThabitEndpointOddFactor
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitRoughComposite (tripleAt)

private abbrev p : ℕ := 633465026041

private theorem p_prime : Nat.Prime p := by
  apply lucas_primality _ (29 : ZMod p)
  · change (29:ZMod 633465026041)^633465026040=1; reduce_mod_char
  · intro q pr dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (633465026040:ℕ)≠0)).mpr ⟨pr,dvd⟩
    have fac : (633465026040:ℕ).primeFactorsList=[2,2,2,3,5,7,11,179,382999] := by decide +kernel
    rw [fac] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> change (29:ZMod 633465026041)^(_/_)≠1 <;> reduce_mod_char <;> decide

private theorem misses {a e d : ℕ} (ha : 0<a) (he : e<2^23)
    (cert : ¬ a*ThabitArchivedSieve.pow2Mod d 23 e≡1 [MOD d]) : ¬d∣a*2^e-1 := by
  intro h
  have z := (ThabitThirdFactor.pow2Mod_spec d 23 e he).mul_left a
  have hit : a*2^e≡1 [MOD d] := ((Nat.modEq_iff_dvd' (Nat.mul_pos ha (Nat.two_pow_pos e))).mpr h).symm
  exact cert (z.trans hit)

private theorem multiplicity_one : ¬p*p∣ThabitNumber.thabitNumber 5002947 := by
  change ¬p*p∣3*2^5002947-1
  exact misses (a:=3) (e:=5002947) (d:=p*p) (by decide) (by decide) (by decide +kernel)

private theorem successor_dvd {p x : ℕ} (hp : p.Prime) (d : p∣x) (exactOne : ¬p*p∣x) : p+1∣sigma 1 x := by
  obtain ⟨u,rfl⟩ := d
  have cop := hp.coprime_iff_not_dvd.mpr (fun hit => exactOne (Nat.mul_dvd_mul_left p hit))
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,ThabitDyadicProducts.sigma_prime hp]
  exact dvd_mul_right ..

private theorem lift_first {n d : ℕ} (hn : 7<n) (hit : d∣sigma 1 (ThabitNumber.thabitNumber (n-1))) : d∣sigma 1 (product n) := by
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  change d∣sigma 1 ((tripleAt n 0*tripleAt n 1)*tripleAt n 2)
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hit _) _

theorem odd_factor : 23∣sigma 1 (product 5002948) := by
  apply lift_first (by decide)
  exact (by decide : 23∣p+1).trans (successor_dvd p_prime ThabitEndpoint5004095.divisor multiplicity_one)

#print axioms odd_factor
end ThabitEndpointOddFactor
