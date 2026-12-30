import ThabitOddCoefficientDivisor
import ThabitPrimePowerBudget
import ThabitQuantitativeCriterion

/-! A quadratic exponent cutoff for a prescribed loss in the dyadic valuation of
the divisor sum. The bit lengths of the odd parts of all shifted prime divisors
are charged to a single budget. -/
namespace ThabitSquareRootLoss
open ArithmeticFunction
open ThabitPrimePowerBudget (shift oddPart weight)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
open ThabitRoughComposite (tripleAt)

private theorem slope {a e p : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : 169≤e)
    (proper : p<a*2^e-1) (div : p∣a*2^e-1) : shift p ≤ 2*(e.sqrt+1)*(weight p+1) := by
  let S := e.sqrt+1
  let L := weight p+1
  obtain ⟨odd,shape,uw⟩ := ThabitPrimePowerBudget.oddPart_spec p
  have b := ThabitOddCoefficientDivisor.quadratic form odd shape proper div (show oddPart p≤2^L from uw)
  have spos : 14≤S := by have := (Nat.le_sqrt (m:=13) (n:=e)).mpr he; dsimp [S]; omega
  have es : e<S*S := Nat.lt_succ_sqrt e
  have lp : 0<L := Nat.succ_pos _
  change shift p ≤ 2*S*L
  by_contra! large
  have comp := Nat.mul_lt_mul_of_pos_left es (show 0<2*L by omega)
  have rhs := Nat.mul_le_mul_right S large.le
  have linear : S+2*L+12 ≤ 2*S*L := by
    have m := Nat.le_mul_of_pos_right (2*weight p) (show 0<S by omega)
    dsimp only [L]; nlinarith only [m,spos]
  have prod := Nat.mul_le_mul_right (shift p) (linear.trans large.le)
  nlinarith only [b,comp,rhs,prod]

private theorem aggregate {x a H K e : ℕ} (hx : 0<x) (good : ThabitSevenCost.ExceptSeven x)
    (ha : a≤9) (near : x<a*2^H*ThabitDyadicSigma.sigmaPart x)
    (lower : e ≤ padicValNat 2 (sigma 1 x)+H)
    (cap : ∀ p, p.Prime → p∣x → shift p ≤ K*(e.sqrt+1)*(weight p+1)) :
    e ≤ ((3*H+13)*(K+1))*((3*H+13)*(K+1)+1) := by
  obtain ⟨card,w,s⟩ := ThabitPrimePowerBudget.near_budgets hx good ha near
  let B := K*(e.sqrt+1)
  have ss : ThabitPrimePowerBudget.total x shift ≤ B*(ThabitPrimePowerBudget.total x weight + x.primeFactors.card) := by
    have h := Finset.sum_le_sum (s:=x.primeFactors) fun p hp =>
      cap p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    simpa only [ThabitPrimePowerBudget.total, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const,smul_eq_mul,mul_one] using h
  have scaled := Nat.mul_le_mul_left B (show ThabitPrimePowerBudget.total x weight+x.primeFactors.card ≤ 3*H+13 by omega)
  have upper : padicValNat 2 (sigma 1 x) ≤ B*(3*H+13)+2*H+8 := by omega
  let D := (3*H+13)*(K+1)
  have lin : e ≤ D*(e.sqrt+1) := by
    dsimp only [D,B] at *
    nlinarith only [lower,upper,Nat.zero_le ((3*H+13)*e.sqrt)]
  have rt : e.sqrt ≤ D := by
    by_contra! h
    have b := Nat.mul_le_mul_left e.sqrt (show D+1≤e.sqrt by omega)
    nlinarith only [Nat.sqrt_le e,lin,b,h]
  exact lin.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right rt 1))

def threshold (H : ℕ) := (9*H+39)*(9*H+40)

/-- A composite entry cannot come within `H` powers of two of the prime value
if the exponent exceeds `(9H+39)(9H+40)`. -/
theorem single {a e H : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : threshold H < e)
    (near : e ≤ padicValNat 2 (sigma 1 (a*2^e-1))+H) : (a*2^e-1).Prime := by
  let x := a*2^e-1
  have coeff : a=3 ∨ a=9 := form.imp_right And.left
  have ap : 0<a := by omega
  have big : 169≤e := by
    have m := Nat.mul_le_mul (show 39≤9*H+39 by omega) (show 40≤9*H+40 by omega)
    change (9*H+39)*(9*H+40)<e at he; omega
  have near' : x < a*2^H*ThabitDyadicSigma.sigmaPart x := by
    have h := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) near)
    have pos := Nat.mul_pos ap (Nat.two_pow_pos e)
    rw [pow_add] at h
    change a*2^e-1 < a*2^H*2^(padicValNat 2 (sigma 1 x))
    calc a*2^e-1 < a*2^e := by omega
         _ ≤ a*(2^(padicValNat 2 (sigma 1 x))*2^H) := h
         _ = _ := by ring
  by_contra no
  have xp : 0<x := by dsimp [x]; have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  have cutoff := aggregate (K:=2) xp (ThabitSevenCost.entry coeff (by omega)) (by omega : a≤9) near' near (by
    intro p hp div
    have xp : 0<a*2^e-1 := by have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
    have proper : p<a*2^e-1 := lt_of_le_of_ne (Nat.le_of_dvd xp div) (fun eq => no (eq ▸ hp))
    exact slope form big proper div)
  unfold threshold at he
  nlinarith only [he,cutoff]

private theorem upper {a e : ℕ} (coef : a=3 ∨ a=9) (exp : 5≤e) :
    padicValNat 2 (sigma 1 (a*2^e-1)) ≤ e := by
  let x := a*2^e-1
  have ap : 0<a := by omega
  have xp : 0<x := by dsimp [x]; have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  have plus : x+1=a*2^e := Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))
  change padicValNat 2 (sigma 1 x) ≤ e
  by_contra! hi
  have dv := (padicValNat_dvd_iff_le (sigma_pos_iff.mpr xp : 0<sigma 1 x).ne').mpr hi.le
  have pp := (ThabitDyadicPrimality.prime_iff coef exp).mpr dv
  have va : padicValNat 2 a=0 := by rcases coef with h|h <;> rw [h] <;> decide +kernel
  rw [ThabitDyadicProducts.sigma_prime pp,plus,padicValNat.mul ap.ne' (Nat.two_pow_pos e).ne',va,padicValNat.prime_pow] at hi
  omega

/-- A loss of at most `H` characterizes a prime triple past a quadratic cutoff. -/
theorem triple {n H : ℕ} (hi : threshold H+1<n) :
    Triple n ↔ 4*n-2 ≤ padicValNat 2 (sigma 1 (product n))+H := by
  have base : 1560 ≤ threshold H := Nat.mul_le_mul (show 39≤9*H+39 by omega) (show 40≤9*H+40 by omega)
  have hn : 7<n := by omega
  let v (i : Fin 3) := padicValNat 2 (sigma 1 (tripleAt n i))
  have pos (i : Fin 3) : 0 < sigma 1 (tripleAt n i) := sigma_pos_iff.mpr (ThabitPrimeIndexTransport.properties hn i).1
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  have sum : padicValNat 2 (sigma 1 (product n))=v 0+v 1+v 2 := by
    change padicValNat 2 (sigma 1 ((tripleAt n 0*tripleAt n 1)*tripleAt n 2))=_
    rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq,
      padicValNat.mul (Nat.mul_pos (pos 0) (pos 1)).ne' (pos 2).ne',padicValNat.mul (pos 0).ne' (pos 1).ne']
  have sp : 0 < sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos (ThabitPrimeIndexTransport.properties hn 0).1
    (ThabitPrimeIndexTransport.properties hn 1).1) (ThabitPrimeIndexTransport.properties hn 2).1)
  constructor
  · intro h; have z := (padicValNat_dvd_iff_le sp.ne').mp ((ThabitTripleDyadic.triple_iff hn).mp h); omega
  intro h
  have h0 : v 0 ≤ n-1 := upper (a:=3) (Or.inl rfl) (by omega : 5≤n-1)
  have h1 : v 1 ≤ n := upper (a:=3) (Or.inl rfl) (by omega : 5≤n)
  have h2 : v 2 ≤ 2*n-1 := upper (a:=9) (Or.inr rfl) (by omega : 5≤2*n-1)
  have odd : Odd (2*n-1) := Nat.odd_iff.mpr (by omega)
  exact ⟨single (H:=H) (e:=n-1) (Or.inl rfl) (by omega) (show n-1≤v 0+H by omega),
    single (H:=H) (e:=n) (Or.inl rfl) (by omega) (show n≤v 1+H by omega),
    single (H:=H) (e:=2*n-1) (Or.inr ⟨rfl,odd⟩) (by omega) (show 2*n-1≤v 2+H by omega)⟩

#print axioms single
#print axioms triple
end ThabitSquareRootLoss
