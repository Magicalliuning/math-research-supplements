import ThabitQuantitativeBound
import ThabitPrefix154686
import ThabitSevenCost


/-! At fixed additive distance from maximal two-adic valuation, only finitely many
composite Thābit entries or failed triples occur. The threshold is effective. -/
namespace ThabitQuantitativeCriterion
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)
open ThabitDyadicSigma (sigmaPart)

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

abbrev scale (H : ℕ) := ThabitQuantitativeBound.scale (9*2^H) (H+5)

theorem single {a e H b : ℕ} (coef : a=3 ∨ a=9) (he : H ≤ e) (pos : 0 < e)
    (width : scale H ≤ 2^b) (hi : b*2^(H+5) ≤ e) (near : e ≤ padicValNat 2 (sigma 1 (a*2^e-1))+H) :
    (a*2^e-1).Prime := by
  let x := a*2^e-1
  let c := a*2^H
  let d := 2^(e-H)
  have ap : 0 < a := by omega
  have large : 3 ≤ a := by omega
  have plus : x+1=a*2^e := Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))
  have shape : x+1=c*d := by
    dsimp [c,d]; rw [Nat.mul_assoc,←pow_add,show H+(e-H)=e by omega,plus]
  have dy : 2∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 1 ≤ e)) a
  have odd : Odd x := Nat.odd_iff.mpr (by omega)
  have el : e < 2^e := Nat.lt_two_pow_self
  have ax := Nat.le_mul_of_pos_left (2^e) ap
  have xp : 1 < x := by have := Nat.mul_le_mul_left a (Nat.two_pow_pos e); omega
  change e ≤ padicValNat 2 (sigma 1 x)+H at near
  have dx : d∣sigma 1 x := (padicValNat_dvd_iff_le (sigma_pos_iff.mpr (by omega : 0 < x) : 0 < sigma 1 x).ne').mpr (show e-H ≤ padicValNat 2 (sigma 1 x) by omega)
  have hit : d ≤ sigmaPart x := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e-H ≤ padicValNat 2 (sigma 1 x) by omega)
  have inequality : x < c*sigmaPart x := by have := Nat.mul_le_mul_left c hit; omega
  have allowed := ThabitSevenCost.entry coef pos
  have divctl (y : ℕ) (yp : 0 < y) (dv : y∣x) : sigmaPart y ≤ 2*y :=
    (ThabitSevenCost.bounds yp (fun p pp h => allowed p pp (h.trans dv))).2
  have cost := (ThabitSevenCost.bounds (by omega : 0 < x) allowed).1
  have card : x.primeFactors.card ≤ H+5 := by
    have scaled := Nat.mul_le_mul_right 4 inequality.le
    have l : (2^x.primeFactors.card)*sigmaPart x ≤ (4*c)*sigmaPart x := by nlinarith only [cost,scaled]
    have limit := Nat.le_of_mul_le_mul_right l (Nat.two_pow_pos (padicValNat 2 (sigma 1 x)))
    have maxc : 4*c < 2^(H+6) := by
      rw [pow_add,Nat.mul_comm (2^H)]; dsimp [c]
      have mul := Nat.mul_lt_mul_of_pos_right (show 4*a < 64 by omega) (Nat.two_pow_pos H)
      simpa only [mul_assoc] using mul
    have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (limit.trans_lt maxc); omega
  by_contra no
  have lim : c ≤ 9*2^H := Nat.mul_le_mul_right _ (by omega)
  have bounded := ThabitQuantitativeBound.finite_bound xp no shape dx inequality odd divctl lim card
  change x ≤ (scale H)^(2^(H+5)) at bounded
  have compare := Nat.pow_le_pow_left width (2^(H+5))
  rw [←pow_mul] at compare
  have highpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have extra := Nat.mul_le_mul_right (2^e) large
  have positive := Nat.two_pow_pos e
  omega

/-- For sufficiently large exponents, every prescribed bounded loss is equivalent to zero loss. -/
theorem triple {H n b : ℕ} (hn : 7 < n) (he : H < n) (width : scale H ≤ 2^b) (hi : b*2^(H+5) < n) :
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
  have h0 : v 0 ≤ n-1 := local_upper (a:=3) (Or.inl rfl) (by omega : 5 ≤ n-1)
  have h1 : v 1 ≤ n := local_upper (a:=3) (Or.inl rfl) (by omega : 5 ≤ n)
  have h2 : v 2 ≤ 2*n-1 := local_upper (a:=9) (Or.inr rfl) (by omega : 5 ≤ 2*n-1)
  exact ⟨single (H:=H) (e:=n-1) (Or.inl rfl) (by omega) (by omega) width (by omega) (show n-1 ≤ v 0+H by omega),
    single (H:=H) (e:=n) (Or.inl rfl) (by omega) (by omega) width (by omega) (show n ≤ v 1+H by omega),
    single (H:=H) (e:=2*n-1) (Or.inr rfl) (by omega) (by omega) width (by omega) (show 2*n-1 ≤ v 2+H by omega)⟩

/-- Six powers of two can be omitted at every exponent above the independent exclusion bound. -/
theorem six {n : ℕ} (hn : 154686 < n) :
    Triple n ↔ 4*n-2 ≤ padicValNat 2 (sigma 1 (product n))+6 :=
  triple (H:=6) (b:=49) (by omega) (by omega) (by decide +kernel)
    (by norm_num; omega)

/-- An exact reformulation of the upstream existence question using the weaker divisibility test. -/
theorem existence_iff :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
      (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 154686, 2^(4*n-8)∣sigma 1 (product n) := by
  constructor
  · rintro ⟨n,hn,full⟩
    have hi := ThabitPrefix154686.witness_gt_154686 hn full
    have dv := (ThabitTripleDyadic.triple_iff hn).mp full
    exact ⟨n,hi,(Nat.pow_dvd_pow 2 (show 4*n-8 ≤ 4*n-2 by omega)).trans dv⟩
  · rintro ⟨n,hi,dv⟩
    have hn : 7 < n := by omega
    have pos : 0 < sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos
      (ThabitPrimeIndexTransport.properties hn 0).1 (ThabitPrimeIndexTransport.properties hn 1).1) (ThabitPrimeIndexTransport.properties hn 2).1)
    have value := (padicValNat_dvd_iff_le pos.ne').mp dv
    exact ⟨n,hn,(six hi).mpr (by omega)⟩

#print axioms single
#print axioms triple
#print axioms six
#print axioms existence_iff
end ThabitQuantitativeCriterion
