import ThabitFactorCountLoss
import ThabitPrefix158178
import ThabitSquareRootLoss

/-! A factor-count bound applied under the near-maximal valuation hypothesis.
This removes the need to know the factorization of the three entries. -/
namespace ThabitQuadraticLossCriterion
open ArithmeticFunction
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)

def threshold (H : ℕ) := 18*(H+5)^2+6*H+16

private theorem single {a e H : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : threshold H<e)
    (near : e≤padicValNat 2 (sigma 1 (a*2^e-1))+H) : (a*2^e-1).Prime := by
  let x := a*2^e-1
  let w := x.primeFactors.card
  change e ≤ padicValNat 2 (sigma 1 x)+H at near
  have coef : a=3 ∨ a=9 := form.imp_right And.left
  have ep : 0<e := Nat.zero_lt_of_lt he
  have m := Nat.mul_le_mul_left a (Nat.two_pow_pos e)
  have hx : 0<x := by dsimp [x]; omega
  have val := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show e≤H+padicValNat 2 (sigma 1 x) by omega)
  have strict : x<a*2^H*ThabitDyadicSigma.sigmaPart x := by
    have lt : x<a*2^e := by dsimp [x]; omega
    simpa only [pow_add,Nat.mul_assoc,ThabitDyadicSigma.sigmaPart,ThabitDyadicSigma.part] using lt.trans_le (Nat.mul_le_mul_left a val)
  have wc : w≤H+5 := (ThabitPrimePowerBudget.near_budgets hx (ThabitSevenCost.entry coef ep) (by omega : a≤9) strict).1
  by_contra no
  have low := ThabitFactorCountLoss.single form ep no near
  change e≤ThabitFactorCountLoss.bound H w at low
  have high := Nat.mul_le_mul wc (show 6*(H+2*w+3)+12≤6*(H+2*(H+5)+3)+12 by omega)
  unfold threshold at he
  unfold ThabitFactorCountLoss.bound at low
  nlinarith only [he,low,high,wc]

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
  have base : 466 ≤ threshold H := by
    have z := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (show 5≤H+5 by omega) 2)
    dsimp [threshold]; nlinarith only [z,Nat.zero_le H]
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

theorem pointwise {n : ℕ} (hn : 158178<n) : Triple n ↔ 2^(4*n-90)∣sigma 1 (product n) := by
  have old : 7<n := by omega
  have lower : threshold 88+1<n := by
    norm_num [threshold]; omega
  have pos : 0<sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos
    (ThabitPrimeIndexTransport.properties old 0).1 (ThabitPrimeIndexTransport.properties old 1).1)
    (ThabitPrimeIndexTransport.properties old 2).1)
  rw [triple lower,padicValNat_dvd_iff_le pos.ne']
  omega

/-- The exact existential target with the weaker divisor-sum threshold. -/
theorem existence_iff :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
      (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 158178, 2^(4*n-90)∣sigma 1 (product n) := by
  constructor
  · rintro ⟨n,lo,h⟩
    have hi := ThabitPrefix158178.witness_gt_158178 lo h
    exact ⟨n,hi,(pointwise hi).mp h⟩
  · rintro ⟨n,hi,h⟩
    exact ⟨n,by omega,(pointwise hi).mpr h⟩

#print axioms triple
#print axioms pointwise
#print axioms existence_iff
end ThabitQuadraticLossCriterion
