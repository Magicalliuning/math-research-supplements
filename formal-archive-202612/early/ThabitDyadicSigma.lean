import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Dyadic contributions of odd prime powers to the divisor sum. The repeated-factor
bound below separates these factors from a possible single factor of seven. -/
namespace ThabitDyadicSigma
open ArithmeticFunction

abbrev part (u : ℕ) := 2^(padicValNat 2 u)
abbrev sigmaPart (u : ℕ) := part (sigma 1 u)

theorem part_le {u : ℕ} (hu : 0<u) : part u≤u := Nat.le_of_dvd hu
  ((padicValNat_dvd_iff_le hu.ne').mpr le_rfl)

theorem sigmaPart_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    sigmaPart (a*b)=sigmaPart a*sigmaPart b := by
  simp only [sigmaPart,part,isMultiplicative_sigma.map_mul_of_coprime cop,
    padicValNat.mul (sigma_pos_iff.mpr ha).ne' (sigma_pos_iff.mpr hb).ne',pow_add]

theorem odd_exponent {p k : ℕ} (hp : p.Prime) (op : Odd p) (ok : Odd k) :
    2*sigmaPart (p^k)=part (p+1)*part (k+1) := by
  have pn := hp.one_lt
  have odd := Nat.odd_iff.mp op
  have eq := padicValNat.pow_two_sub_pow (x:=p) (y:=1) pn (by omega) (by omega) (Nat.succ_ne_zero k)
    (show Even (k+1) from by rw [Nat.even_iff]; have := Nat.odd_iff.mp ok; omega)
  rw [one_pow] at eq
  change padicValNat 2 (p^(k+1)-1)+1=padicValNat 2 (p+1)+padicValNat 2 (p-1)+padicValNat 2 (k+1) at eq
  have geom : (sigma 1 (p^k))*(p-1)=p^(k+1)-1 := by rw [sigma_one_apply_prime_pow hp,geom_sum_mul_of_one_le pn.le]
  have sp : 0 < sigma 1 (p^k) := sigma_pos_iff.mpr (pow_pos hp.pos _)
  rw [←geom,padicValNat.mul sp.ne' (by omega)] at eq
  have ex : 1+padicValNat 2 (sigma 1 (p^k))=padicValNat 2 (p+1)+padicValNat 2 (k+1) := by omega
  change 2*2^(padicValNat 2 (sigma 1 (p^k)))=2^(padicValNat 2 (p+1))*2^(padicValNat 2 (k+1))
  rw [←pow_add,←ex,pow_add,pow_one]

theorem even_exponent {p k : ℕ} (hp : p.Prime) (op : Odd p) (ek : Even k) : sigmaPart (p^k)=1 := by
  have odd : p≡1 [MOD 2] := Nat.odd_iff.mp op
  have sums (m : ℕ) : (∑ i ∈ Finset.range m,p^i)≡m [MOD 2] := by
    induction m with
    | zero => exact Nat.ModEq.refl 0
    | succ m ih => rw [Finset.sum_range_succ]; simpa only [one_pow] using ih.add (odd.pow m)
  have eq := sums (k+1)
  rw [←sigma_one_apply_prime_pow hp] at eq
  have ev := Nat.even_iff.mp ek
  have nd : ¬ 2∣sigma 1 (p^k) := by change _%2=(k+1)%2 at eq; omega
  simp [sigmaPart,part,padicValNat.eq_zero_of_not_dvd nd]

private theorem grows {p k : ℕ} (hp : 5≤p) (hk : 3≤k) : 36*(p+1)*(k+1)<7*p^k := by
  induction k,hk using Nat.le_induction with
  | base =>
    have cube := Nat.pow_le_pow_left hp 2
    have s := Nat.mul_le_mul_left p cube
    nlinarith only [hp,s]
  | succ k hk ih =>
    have right := Nat.mul_lt_mul_of_pos_right ih (by omega : 0<p)
    have le := Nat.mul_le_mul_left (36*(p+1)) (show k+1+1≤(k+1)*p by nlinarith)
    rw [pow_succ]; nlinarith only [right,le]

theorem repeated {p k : ℕ} (hp : p.Prime) (op : Odd p) (five : 5≤p) (hk : 2≤k) :
    72*sigmaPart (p^k)<7*p^k := by
  rcases Nat.even_or_odd k with ev|od
  · rw [even_exponent hp op ev]; have lo := Nat.pow_le_pow_right hp.pos hk
    have sq := Nat.pow_le_pow_left five 2; nlinarith only [lo,sq]
  · have eq := odd_exponent hp op od
    have le := Nat.mul_le_mul (part_le (by omega : 0<p+1)) (part_le (by omega : 0<k+1))
    have g := grows five (show 3≤k by rcases od with ⟨j,hj⟩; omega)
    nlinarith only [eq,le,g]

#print axioms odd_exponent
#print axioms even_exponent
#print axioms repeated
end ThabitDyadicSigma
