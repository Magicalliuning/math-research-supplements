import ThabitCubicDivisors

/-! A divisor `p = u*2^t-1` of a Thābit entry gives a short congruence once its
exponent is divided by `t`. Using the nearer multiple of `t` gives a bound on
the two-adic size of `p+1` in terms of its odd cofactor. -/
namespace ThabitOddCoefficientDivisor

private theorem equality_exception {a e u t q p : ℕ} (form : a=3 ∨ a=9 ∧ Odd e)
    (ut : p+1=u*2^t) (proper : p<a*2^e-1) (ex : e=t*q) (eq : a=u^q) : False := by
  have alim : 3≤a ∧ a≤9 := by rcases form with h|h <;> omega
  have uq : 1<u := by
    by_contra! sm
    interval_cases u
    · cases q <;> simp_all
    · simp_all
  by_cases large : 4≤q
  · have ht := (Nat.pow_le_pow_left uq (4:ℕ)).trans (Nat.pow_le_pow_right (by omega : 0<u) large)
    norm_num at ht
    omega
  interval_cases q
  · simp_all
  · simp_all; omega
  · rcases form with f|⟨_,k,hk⟩
    · have := Nat.pow_le_pow_left uq 2; norm_num at this; omega
    · omega
  · by_cases u2 : u=2
    · norm_num [u2] at eq; omega
    · have := Nat.pow_le_pow_left (by omega : 3≤u) 3; norm_num at this; omega

/-- The two positive residues are too small to agree except when the candidate
divisor is the entry itself. The two half-block bounds share the same parameters. -/
theorem reject {a e u t q r p : ℕ} (form : a=3 ∨ a=9 ∧ Odd e)
    (odd : Odd u) (ut : p+1=u*2^t) (proper : p<a*2^e-1) (div : p∣a*2^e-1)
    (ex : e=t*q+r) (rem : r<t) (h1 : a*2^(t/2)<p)
    (h2 : 2^(t/2)*u^(q+1)<p) : False := by
  have ap : 0<a := by rcases form with h|h <;> omega
  have one : u*2^t ≡ 1 [MOD p] := by rw [←ut]; exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1
  have full : a*2^e ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (Nat.mul_pos ap (Nat.two_pow_pos e))).mpr div).symm
  have forward : a*2^r ≡ u^q [MOD p] := calc
    a*2^r ≡ a*2^r*(u*2^t)^q [MOD p] := by simpa using (one.pow q).symm.mul_left (a*2^r)
    _ = (a*2^e)*u^q := by rw [ex,pow_add,pow_mul,mul_pow]; ring
    _ ≡ u^q [MOD p] := by simpa using full.mul_right (u^q)
  have obs {x y : ℕ} (h : x ≡ y [MOD p]) (hx : x<p) (hy : y<p) : x=y := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using h
  by_cases low : r≤t/2
  · have upos : 0<u := by obtain ⟨s,hs⟩ := odd; omega
    have b1 := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) low)
    have b2 := (Nat.pow_le_pow_right upos (Nat.le_succ q)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (t/2)))
    have eq := obs forward (b1.trans_lt h1) (b2.trans_lt h2)
    by_cases z : r=0
    · rw [z,pow_zero,mul_one] at eq; exact equality_exception form ut proper (by simpa [z] using ex) eq
    · have dv : 2∣a*2^r := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 1≤r)) a
      exact (odd.pow.not_two_dvd_nat) (eq ▸ dv)
  · have back : a ≡ 2^(t-r)*u^(q+1) [MOD p] := calc
      a ≡ a*(u*2^t) [MOD p] := by simpa using one.symm.mul_left a
      _ = (a*2^r)*(2^(t-r)*u) := by
        have he : (2:ℕ)^t=2^r*2^(t-r) := by rw [←pow_add]; congr 1; omega
        rw [he]; ring
      _ ≡ u^q*(2^(t-r)*u) [MOD p] := forward.mul_right _
      _ = 2^(t-r)*u^(q+1) := by rw [pow_succ]; ring
    have b1 := Nat.le_mul_of_pos_right a (Nat.two_pow_pos (t/2))
    have b2 := Nat.mul_le_mul_right (u^(q+1)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t-r≤t/2 by omega))
    have eq := obs back (b1.trans_lt h1) (b2.trans_lt h2)
    have dv : 2∣2^(t-r)*u^(q+1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 1≤t-r)) _
    rw [←eq] at dv; rcases form with h|h <;> omega

/-- Integer form of the bound from the nearer multiple of `t`, valid without primality of `p`. -/
theorem width {a e u t p L : ℕ} (form : a=3 ∨ a=9 ∧ Odd e)
    (odd : Odd u) (ut : p+1=u*2^t) (proper : p<a*2^e-1) (div : p∣a*2^e-1)
    (le : u≤2^L) : t ≤ 2*(L*(e/t+1)+6) := by
  by_contra! bad
  have tp : 0<t := by omega
  have up : 0<u := by obtain ⟨s,hs⟩ := odd; omega
  have exp : e=t*(e/t)+e%t := (Nat.div_add_mod e t).symm
  have aa : a≤16 := by rcases form with h|h <;> omega
  have part : 2^(t-2)<p := by
    have hh := Nat.le_mul_of_pos_left (2^t) up
    have times : 2^t=2^(t-2)*4 := by
      calc (2:ℕ)^t = 2^((t-2)+2) := by congr 1; omega
           _ = 2^(t-2)*4 := by rw [pow_add]; norm_num
    have := Nat.two_pow_pos (t-2); omega
  apply reject form odd ut proper div exp (Nat.mod_lt _ tp)
  · apply lt_of_le_of_lt _ part
    have b := Nat.mul_le_mul_right (2^(t/2)) aa
    calc a*2^(t/2) ≤ (2:ℕ)^4*2^(t/2) := b
         _ = 2^(4+t/2) := (pow_add ..).symm
         _ ≤ 2^(t-2) := Nat.pow_le_pow_right (by decide) (by omega)
  · apply lt_of_le_of_lt _ part
    have b := Nat.pow_le_pow_left le (e/t+1)
    rw [←pow_mul] at b
    calc 2^(t/2)*u^(e/t+1) ≤ 2^(t/2)*2^(L*(e/t+1)) := Nat.mul_le_mul_left _ b
         _ = 2^(t/2+L*(e/t+1)) := (pow_add ..).symm
         _ ≤ 2^(t-2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- In particular `t` satisfies a quadratic inequality whose linear coefficient
is given by the bit bound on its odd cofactor. -/
theorem quadratic {a e u t p L : ℕ} (form : a=3 ∨ a=9 ∧ Odd e)
    (odd : Odd u) (ut : p+1=u*2^t) (proper : p<a*2^e-1) (div : p∣a*2^e-1)
    (le : u≤2^L) : t^2 ≤ 2*L*e+(2*L+12)*t := by
  have b := Nat.mul_le_mul_right t (width form odd ut proper div le)
  have m := Nat.mul_le_mul_left (2*L) (Nat.div_mul_le_self e t)
  nlinarith only [b,m]

#print axioms width
#print axioms quadratic

#print axioms reject
end ThabitOddCoefficientDivisor
