import ThabitFermatFactors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The quadratic character distinguishing the large prime factor of `(r-1)/2`. -/
namespace ThabitOrderCharacter
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)

/-- Divisors of `1 + c*x^2` have positive character at `-c`. -/
theorem divisor_character {c x d : ℕ} (h : d ∣ c*x^2+1) : J(-(c:ℤ) | d)=1 := by
  have z := (ZMod.natCast_eq_zero_iff ..).mpr h
  push_cast at z
  have cong : (-((c:ℤ))*(x:ℤ)^2 : ℤ) ≡ 1 [ZMOD d] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast; linear_combination -z
  have sym := jacobiSym.mod_left' cong
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.one_left] at sym
  rcases jacobiSym.trichotomy (x:ℤ) d with h0|h1|hn
  · simp [h0] at sym
  · simpa [h1] using sym
  · simpa [hn] using sym

/-- On odd indices `c=3`, and on even indices `c=6`. -/
def coefficient (n : ℕ) : ℕ := if n%2=1 then 3 else 6

private theorem shape {n : ℕ} (hn : 5≤n) : thabitNumber (n-1)+2 =
    coefficient n * (2^((n-1)/2))^2+1 := by
  have s := Nat.two_pow_pos (n-1)
  unfold thabitNumber coefficient
  split_ifs with h
  · rw [← pow_mul,show (n-1)/2*2=n-1 by omega]; omega
  · have e : n-1=((n-1)/2*2)+1 := by omega
    rw [←pow_mul]
    conv_lhs => rw [e,pow_succ]
    have := Nat.two_pow_pos ((n-1)/2*2)
    omega

private theorem first_character {n : ℕ} (hn : 5≤n) : J(-((coefficient n):ℤ) | thabitNumber (n-1))= -1 := by
  let p := thabitNumber (n-1)
  have d : 8 ∣ (2:ℕ)^(n-1) := Nat.pow_dvd_pow 2 (by omega : 3≤n-1)
  have val : p+1=3*2^(n-1) := by dsimp [p,thabitNumber]; have := Nat.two_pow_pos (n-1); omega
  have m : p%24=23 := by omega
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  change J(-((coefficient n):ℤ) | p)= -1
  unfold coefficient
  split_ifs <;> norm_num only [Nat.cast_ofNat] <;> rw [jacobiSym.mod_right _ odd]
  · change J(-3 | p%12)= -1; rw [show p%12=11 by omega]; norm_num
  · change J(-6 | p%24)= -1; rw [m]; norm_num

/-- For every divisor of `(r-1)/2`, its Jacobi symbol determines whether it
contains the factor `p`, without factoring `p+2`. -/
theorem large_factor_iff {n t : ℕ} (hn : 5≤n) (hp : (thabitNumber (n-1)).Prime)
    (ht : t ∣ thabitNumber (n-1)*(thabitNumber (n-1)+2)) :
    thabitNumber (n-1) ∣ t ↔ J(-((coefficient n):ℤ) | t)= -1 := by
  let p := thabitNumber (n-1)
  change p ∣ t ↔ _
  change t ∣ p*(p+2) at ht
  have char (d : ℕ) (hd : d ∣ p+2) : J(-((coefficient n):ℤ) | d)=1 := by
    apply divisor_character (x:=2^((n-1)/2)); simpa only [←shape hn] using hd
  have nz : 0<p*(p+2) := Nat.mul_pos hp.pos (by omega)
  have tpos : 0<t := Nat.pos_of_dvd_of_pos ht nz
  constructor
  · rintro ⟨u,rfl⟩
    have hdiv : u ∣ p+2 := (Nat.dvd_of_mul_dvd_mul_left hp.pos ht)
    rw [jacobiSym.mul_right' _ hp.ne_zero (by rintro rfl; simp at tpos),char u hdiv,first_character hn]; decide
  · intro h; by_contra no
    have cop : t.Coprime p := (hp.coprime_iff_not_dvd.mpr no).symm
    have one := char t (cop.dvd_of_dvd_mul_left ht)
    omega

/-- A negative order character certifies the third prime under an odd Fermat
congruence. The hypotheses contain no factorization of `p+2`. -/
theorem prime_of_order_character {n a : ℕ} (hn : 5≤n) (ha : 0<a)
    (hp : (thabitNumber (n-1)).Prime) :
    let p := thabitNumber (n-1)
    let r := 2*p*(p+2)+1
    (a:ZMod r)^(p*(p+2))=1 → J(-((coefficient n):ℤ) | orderOf (a:ZMod r))= -1 → r.Prime := by
  let p := thabitNumber (n-1)
  let r := 2*p*(p+2)+1
  change (a:ZMod r)^(p*(p+2))=1 → J(-((coefficient n):ℤ) | orderOf (a:ZMod r))= -1 → r.Prime
  intro h char
  have ht := orderOf_dvd_of_pow_eq_one h
  have big : 5≤p := by
    have e : 2^2≤(2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [p,thabitNumber]; omega
  have hpd : p ∣ orderOf (a:ZMod r) := (large_factor_iff hn hp ht).mpr char
  by_contra composite
  have full : (a:ZMod r)^(r-1)=1 := by
    rw [show r-1=(p*(p+2))*2 by dsimp [r]; ring,pow_mul,h,one_pow]
  have short := ThabitJointCertificate.third_fermat_exception hp big ha full composite
  have divides : p ∣ 2*(p+2) := hpd.trans (orderOf_dvd_of_pow_eq_one short)
  rcases hp.dvd_mul.mp divides with two | add
  · have := Nat.le_of_dvd (by decide : 0<2) two; omega
  · have two := (Nat.dvd_add_right (dvd_refl p)).mp add
    have := Nat.le_of_dvd (by decide : 0<2) two; omega

#print axioms large_factor_iff
#print axioms prime_of_order_character
end ThabitOrderCharacter
