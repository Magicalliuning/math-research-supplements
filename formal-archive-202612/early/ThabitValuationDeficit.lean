import ThabitTripleDyadic
import ThabitPrimeRoughMultiplicity

/-! Bounds on the two-adic divisor sum from the number of distinct prime divisors,
and prime-index residue classes where the loss is arbitrarily large. -/
namespace ThabitValuationDeficit
open ArithmeticFunction
open ThabitRoughComposite (tripleAt)
open ThabitLogarithmicEscape (product)
open ThabitDyadicProducts (Allowed)
open ThabitDyadicSigma (sigmaPart)

/-- Each distinct prime costs a factor of at least `5/2` against the size of the number. -/
theorem factor_cost (m : ℕ) (hm : 0 < m) (ok : Allowed m) :
    5^m.primeFactors.card*sigmaPart m ≤ 2^m.primeFactors.card*m ∧
    2^m.primeFactors.card*sigmaPart m ≤ m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => decide +kernel
  | prime_pow p k hp hk =>
    have big : 1 < p^k := one_lt_pow' hp.one_lt hk.ne'
    have est := (ThabitDyadicProducts.bounds _ big ok).1
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.card_singleton,pow_one,pow_one]
    exact ⟨est,by omega⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨a1,a2⟩ := ia (by omega) (fun p pp dv => ok p pp (dvd_mul_of_dvd_left dv b))
    obtain ⟨b1,b2⟩ := ib (by omega) (fun p pp dv => ok p pp (dvd_mul_of_dvd_right dv a))
    rw [cop.primeFactors_mul,Finset.card_union_of_disjoint cop.disjoint_primeFactors,
      ThabitDyadicSigma.sigmaPart_mul (by omega) (by omega) cop,pow_add,pow_add]
    constructor
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul a1 b1
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul a2 b2

private theorem mersenne_bound {n p t : ℕ} (pp : p.Prime) (dv : p ∣ product n) (h : p+1=2^t) : p≤7 := by
  have ht : 2≤t := by
    by_contra! small; have := pp.two_le; interval_cases t <;> norm_num at h <;> omega
  have pg : p=2^t-1 := by omega
  have lim {j e : ℕ} (s : p ∣ (2^j+1)*2^e-1) (jpos : 0<j) (jle : j≤3) : p≤7 := by
    rw [pg] at s
    have dj := (ThabitMersenneDivisors.iff_dvd ht j e).mp s
    have tle := Nat.le_of_dvd jpos dj.2
    have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t≤3 by omega)
    omega
  rcases pp.dvd_mul.mp dv with h12|h3
  · rcases pp.dvd_mul.mp h12 with h1|h2
    · exact lim (j:=1) (e:=n-1) h1 (by decide) (by decide)
    · exact lim (j:=1) (e:=n) h2 (by decide) (by decide)
  · exact lim (j:=3) (e:=2*n-1) h3 (by decide) (by decide)

private theorem size_bound {n : ℕ} (hn : 7<n) : product n < 2^(4*n+5) := by
  let a := 3*2^(n-1); let b := 3*2^n; let c := 9*2^(2*n-1)
  have ap : 0<a := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have bp : 0<b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have cp : 0<c := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have upper : product n ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)) (Nat.sub_le c 1)
  have eq : a*b*c=81*2^(4*n-2) := by
    dsimp [a,b,c]; rw [show 4*n-2=(n-1+n)+(2*n-1) by omega,pow_add,pow_add];ring
  have up := Nat.mul_lt_mul_of_pos_right (by decide : 81<(2:ℕ)^7) (Nat.two_pow_pos (4*n-2))
  rw [←pow_add,show 7+(4*n-2)=4*n+5 by omega] at up
  exact upper.trans_lt (eq ▸ up)

/-- A bound valid at every exponent whose product has no prime factor at most seven. -/
theorem valuation_card {n : ℕ} (hn : 7<n) (rough : ∀ p, p.Prime → p ∣ product n → 7<p) :
    padicValNat 2 (sigma 1 (product n))+(product n).primeFactors.card ≤ 4*n+4 := by
  have ok : Allowed (product n) := by
    intro p pp dv; have gt := rough p pp dv; exact ⟨by omega,fun t he => (not_le_of_gt gt) (mersenne_bound pp dv he)⟩
  have pos (i : Fin 3) := (ThabitPrimeIndexTransport.properties hn i).1
  have nz : 0<product n := Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2)
  have est := (factor_cost _ nz ok).2.trans_lt (size_bound hn)
  change 2^(product n).primeFactors.card * 2^(padicValNat 2 (sigma 1 (product n))) < _ at est
  rw [←pow_add] at est
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp est; omega

/-- The entire reduced residue class contains no witness, with arbitrarily prescribed valuation loss. -/
theorem progression (B H N : ℕ) : ∃ p>N, ∃ M>0, p.Prime ∧ p.Coprime M ∧
    ∀ n>p, n≡p [MOD M] → (∀ d, d.Prime → d ∣ product n → B<d) ∧
      padicValNat 2 (sigma 1 (product n))+H < 4*n-2 := by
  obtain ⟨p,pN,M,mp,pp,cp,cls⟩ := ThabitPrimeRoughMultiplicity.reduced_class (max B 7) (H+7) (max N 7)
  refine ⟨p,(le_max_left ..).trans_lt pN,M,mp,pp,cp,?_⟩
  intro n np same
  have hn : 7<n := (le_max_right ..).trans_lt (pN.trans np)
  have c := cls n np same
  have all (d : ℕ) (pd : d.Prime) (dv : d ∣ product n) : max B 7<d := by
    rcases pd.dvd_mul.mp dv with h|h
    · rcases pd.dvd_mul.mp h with h|h
      · exact (c 0).2 d pd h
      · exact (c 1).2 d pd h
    · exact (c 2).2 d pd h
  have top := valuation_card hn (fun d pd dv => (le_max_right ..).trans_lt (all d pd dv))
  have sizes := ThabitProductPrimeFactors.distinct_factor_count hn
  have first := (c 0).1
  exact ⟨fun d pd dv => (le_max_left ..).trans_lt (all d pd dv),by omega⟩

#print axioms factor_cost
#print axioms valuation_card
#print axioms progression
end ThabitValuationDeficit
