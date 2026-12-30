import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BealOddPrimeCofactor

/-- Reduce the cofactor after dividing in the integers. This works even when
the linear factor vanishes in the residue ring. -/
theorem cofactor {u v f m p : ℕ} (hl : 0 < u+v) (ho : Odd p) (dm : m ∣ u+v)
    (fac : (u+v)*f = u^p+v^p) :
    (f : ZMod m) = (p : ZMod m)*(u : ZMod m)^(p-1) := by
  let F := ∑ i ∈ Finset.range p, (u : ℤ)^i * (-(v : ℤ))^(p-1-i)
  have geom := geom_sum₂_mul (u : ℤ) (-(v : ℤ)) p
  change F * _ = _ at geom
  rw [ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at geom
  have cast_fac : ((u : ℤ)+v)*f = (u : ℤ)^p+(v : ℤ)^p := by exact_mod_cast fac
  have pos : 0 < (u : ℤ)+v := by exact_mod_cast hl
  have eq : F = (f : ℤ) := by
    apply mul_right_cancel₀ pos.ne'
    rw [geom, mul_comm (f : ℤ), cast_fac]
  have zero : (u : ZMod m)+v = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr dm
  have negv : -(v : ZMod m) = u := by linear_combination -zero
  have image := congrArg (Int.castRingHom (ZMod m)) eq
  simpa [F, negv, geom_sum₂_self] using image.symm

private theorem square_mod_eight (x : ZMod 8) (h : x.val%2=1) : x^2=1 := by
  revert x
  decide

/-- When eight divides the linear factor, the odd cofactor remembers the
exponent modulo eight. -/
theorem mod_eight {u v f p : ℕ} (hu : Odd u) (ho : Odd p) (dm : 8 ∣ u+v)
    (fac : (u+v)*f = u^p+v^p) : (f : ZMod 8) = p := by
  have h := cofactor (by have := hu.pos; omega) ho dm fac
  obtain ⟨k,hk⟩ := ho
  have oddval : (u : ZMod 8).val%2=1 := by
    rw [ZMod.val_natCast]
    have := Nat.odd_iff.mp hu
    omega
  have powone : (u : ZMod 8)^(p-1)=1 := by
    rw [show p-1=2*k by omega, pow_mul, square_mod_eight _ oddval, one_pow]
  simpa only [powone,mul_one] using h

#print axioms mod_eight

/-- If the linear factor is `2^n`, the parity of `n` determines which
congruence to test. Here `t` is half the output base. -/
theorem power_two_linear {u v t p n : ℕ} (cop : u.Coprime v) (ho : Odd p)
    (hn : 2 < n) (lin : u+v = 2^n) (eqn : u^p+v^p = (2*t)^n) (ht : Odd t) :
    (Even n → (p : ZMod 8) = 1) ∧ (Odd n → (t : ZMod 8) = p) := by
  have dl : 8 ∣ u+v := lin ▸ (pow_dvd_pow 2 (by omega : 3 ≤ n))
  have nu : ¬ 2 ∣ u := by
    intro du
    have dav : 2 ∣ u+v := (by decide : 2 ∣ 8).trans dl
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2,Nat.prime_two,du,(Nat.dvd_add_iff_right du).mpr dav⟩) cop
  have fac : (u+v)*t^n = u^p+v^p := by rw [lin, eqn, mul_pow]
  have h := mod_eight (Nat.odd_iff.mpr (by omega)) ho dl fac
  rw [Nat.cast_pow] at h
  have sq : (t : ZMod 8)^2 = 1 := by
    apply square_mod_eight
    rw [ZMod.val_natCast]
    have := Nat.odd_iff.mp ht
    omega
  constructor
  · rintro ⟨k,hk⟩
    simpa only [show n=2*k by omega,pow_mul,sq,one_pow] using h.symm
  · rintro ⟨k,hk⟩
    simpa only [show n=2*k+1 by omega,pow_succ,pow_mul,sq,one_pow,one_mul] using h

#print axioms power_two_linear
end BealOddPrimeCofactor
