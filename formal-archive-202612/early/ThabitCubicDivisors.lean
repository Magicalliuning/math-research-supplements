import ThabitNoProperPowers
import ThabitDyadicSigma

/-! Proper divisors congruent to either sign of one at a cubic threshold. -/
namespace ThabitCubicDivisors

private theorem rigid_int {D S p q u : ℤ} (hD : 2≤D) (hs : S<D)
    (hp : 1<p) (hq : 1<q) (shape : p*q+1=D^2*S) (hm : p+1=D*u) : S=u^2 := by
  let v := u*q-D*S
  have eq : q=D*v+1 := by dsimp [v]; linear_combination q*hm-shape
  have up : 1≤u := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (show 0≤D by omega) (show u≤0 by omega); omega
  have vp : 1≤v := by
    by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (show 0≤D by omega) (show v≤0 by omega); omega
  have balance : u-v=D*(S-u*v) := by
    apply mul_left_cancel₀ (show D≠0 by omega)
    linear_combination shape - q*hm - (D*u-1)*eq
  have small : p*q+1<D^3 := by
    rw [shape, pow_succ D 2]; exact mul_lt_mul_of_pos_left hs (sq_pos_of_pos (show 0<D by omega))
  have ub : u≤D := by
    by_contra! hu
    have pmin := mul_le_mul_of_nonneg_left (show D+1≤u by omega) (show 0≤D by omega)
    have qmin := mul_le_mul_of_nonneg_left vp (show 0≤D by omega)
    have mul := mul_le_mul (show D*(D+1)-1≤p by linarith) (show D+1≤q by linarith)
      (show 0≤D+1 by omega) (by omega : 0≤p)
    nlinarith only [mul,small,hD,sq_nonneg D]
  have vb : v≤D := by
    by_contra! hv
    have pmin := mul_le_mul_of_nonneg_left up (show 0≤D by omega)
    have qmin := mul_le_mul_of_nonneg_left (show D+1≤v by omega) (show 0≤D by omega)
    have mul := mul_le_mul (show D-1≤p by linarith) (show D*(D+1)+1≤q by linarith)
      (show 0≤D*(D+1)+1 by positivity) (by omega : 0≤p)
    nlinarith only [mul,small]
  have same : S=u*v := by
    rcases lt_trichotomy S (u*v) with h|h|h
    · have := mul_le_mul_of_nonneg_left (show S-u*v≤ -1 by omega) (show 0≤D by omega); linarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1≤S-u*v by omega) (show 0≤D by omega); linarith
  rw [same,sub_self,mul_zero] at balance
  rw [same,show v=u by omega,pow_two]

/-- If `D²` divides `N+1<D³`, a proper divisor equal to minus one modulo `D`
forces the two factors to be consecutive odd numbers about the square root of `N+1`. -/
theorem square_of_factor {D N p q : ℕ} (hD : 2≤D) (bound : N+1<D^3)
    (dvd : D^2∣N+1) (hp : 1<p) (hq : 1<q) (fac : N=p*q) (hm : D∣p+1) :
    N+1=(p+1)^2 := by
  obtain ⟨S,hs⟩ := dvd
  obtain ⟨u,hu⟩ := hm
  have small : S<D := by
    rw [hs,pow_succ] at bound; exact Nat.lt_of_mul_lt_mul_left bound
  have eq : (S:ℤ)=(u:ℤ)^2 := rigid_int (D:=(D:ℤ)) (p:=(p:ℤ)) (q:=(q:ℤ))
    (by exact_mod_cast hD) (by exact_mod_cast small) (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast (fac ▸ hs : p*q+1=D^2*S)) (by exact_mod_cast hu)
  have sq : S=u^2 := by exact_mod_cast eq
  rw [hs,sq,hu,mul_pow]

/-- Both residue signs force a square, since the cofactor has the opposite sign. -/
theorem square_of_either {D N p q : ℕ} (hD : 2≤D) (bound : N+1<D^3)
    (dvd : D^2∣N+1) (hp : 1<p) (hq : 1<q) (fac : N=p*q)
    (sign : D∣p+1 ∨ D∣p-1) : ∃ z : ℕ, N+1=z^2 := by
  rcases sign with minus|plus
  · exact ⟨p+1,square_of_factor hD bound dvd hp hq fac minus⟩
  · have congr := ((Nat.modEq_iff_dvd' (by omega : 1≤p)).mpr plus).mul_right q
    rw [one_mul,←fac] at congr
    have dx : D∣N+1 := (dvd_pow_self D (by decide : 2≠0)).trans dvd
    have dq : D∣q+1 := ((congr.add_right 1).dvd_iff dvd_rfl).mpr dx
    exact ⟨q+1,square_of_factor hD bound dvd hq hp (fac.trans (Nat.mul_comm ..)) dq⟩

/-- The additions of one in the two linear entries and the odd-index quadratic entry are nonsquares. -/
theorem nonsquare {a e : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (z : ℕ) : a*2^e≠z^2 := by
  intro eq
  rcases form with h|⟨h,he⟩
  · subst a
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have v := congrArg (padicValNat 3) eq
    rw [padicValNat.mul (by decide) (Nat.two_pow_pos e).ne',padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣2),padicValNat.self (by decide),padicValNat.pow] at v
    omega
  · subst a
    have v := congrArg (padicValNat 2) eq
    rw [padicValNat.mul (by decide) (Nat.two_pow_pos e).ne',padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣9),padicValNat.self (by decide),padicValNat.pow] at v
    obtain ⟨r,hr⟩ := he; omega

/-- A composite entry of exponent `e` has no proper divisor congruent to either
sign of one modulo `2^(e/3+2)`. This applies separately to each of the three entries. -/
theorem exclude_sign {a e p q : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (exp : 10≤e)
    (hp : 1<p) (hq : 1<q) (fac : a*2^e-1=p*q) :
    ¬(2^(e/3+2)∣p+1 ∨ 2^(e/3+2)∣p-1) := by
  intro sign
  let D := 2^(e/3+2)
  have apos : 0<a := by rcases form with h|h <;> omega
  have shape : a*2^e-1+1=a*2^e := Nat.sub_add_cancel (Nat.mul_pos apos (Nat.two_pow_pos e))
  have dpos : 2≤D := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤e/3+2 by omega)
  have dvd : D^2∣a*2^e := by
    dsimp [D]; rw [←pow_mul]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) a
  have bound : a*2^e<D^3 := by
    have aa : a<16 := by rcases form with h|h <;> omega
    have b := Nat.mul_lt_mul_of_pos_left aa (Nat.two_pow_pos e)
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e+4≤(e/3+2)*3 by omega)
    dsimp [D]; rw [←pow_mul]; apply lt_of_lt_of_le _ h
    rw [pow_add,mul_comm a]; exact b
  obtain ⟨z,hz⟩ := square_of_either dpos (shape.trans_lt bound) (shape ▸ dvd) hp hq fac sign
  exact nonsquare form z (shape.symm.trans hz)

#print axioms square_of_factor
#print axioms square_of_either
#print axioms nonsquare
#print axioms exclude_sign
end ThabitCubicDivisors
