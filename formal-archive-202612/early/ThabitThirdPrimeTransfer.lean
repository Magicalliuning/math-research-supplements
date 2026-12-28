import ThabitTransferClasses
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Linear indices reached by a third-entry prime factor congruent to 7 modulo 8. -/
namespace ThabitThirdPrimeTransfer
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

private theorem centered {d a e : ℕ} (ha : 0<a) : d ∣ a*2^e-1 ↔ (a:ZMod d)*2^e=1 := by
  have pos := Nat.mul_pos ha (Nat.two_pow_pos e)
  rw [←Nat.modEq_iff_dvd' pos,Nat.ModEq.comm,←ZMod.natCast_eq_natCast_iff]; push_cast; rfl

private theorem euler {p : ℕ} [Fact p.Prime] (a : ℤ) : (a:ZMod p)^(p/2)=(J(a | p):ZMod p) := by
  rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow]

private theorem two_half {p : ℕ} [Fact p.Prime] (res : p%8=7) : (2:ZMod p)^(p/2)=1 := by
  have sign : J(2 | p)=1 := by
    rw [jacobiSym.mod_right 2 (Nat.odd_iff.mpr (by omega))]; change J(2 | p%8)=1; rw [res]; norm_num
  simpa only [Int.cast_ofNat,sign,Int.cast_one] using euler (p:=p) 2

/-- For residue 23, a third-entry divisor recurs in the linear sequence at a specified exponent. -/
theorem seed_23 {p m : ℕ} (hp : p.Prime) (res : p%24=23) (hm : 0 < m) (hit : p ∣ third m) :
    p ∣ thabitNumber (m+(p-3)/4) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two := two_half (p:=p) (by omega)
  have sign : J(3 | p)=1 := by
    rw [jacobiSym.mod_right 3 (Nat.odd_iff.mpr (by omega))]; change J(3 | p%12)=1; rw [show p%12=11 by omega]; norm_num
  have three : (3:ZMod p)^(p/2)=1 := by simpa only [Int.cast_ofNat,sign,Int.cast_one] using euler (p:=p) 3
  let e := m+(p-3)/4
  let x : ZMod p := 3*2^e
  have h := (centered (d:=p) (e:=2*m-1) (by decide : 0<9)).mp hit
  simp only [Nat.cast_ofNat] at h
  have sq : x^2=1 := by
    dsimp [x]; rw [mul_pow,←pow_mul,show e*2=2*m-1+p/2 by dsimp [e]; omega,pow_add,←mul_assoc]
    rw [show (3:ZMod p)^2=9 by norm_num,h,two,one_mul]
  have half : x^(p/2)=1 := by dsimp [x]; rw [mul_pow,pow_right_comm (2:ZMod p) e (p/2),two,three,one_pow,mul_one]
  rw [show p/2=2*(p/4)+1 by omega,pow_succ,pow_mul,sq,one_pow,one_mul] at half
  exact (centered (d:=p) (e:=e) (by decide : 0<3)).mpr (by simpa only [Nat.cast_ofNat] using half)

/-- For residue 7, no linear entry has this prime divisor, at any exponent. -/
theorem never_linear_7 {p : ℕ} (hp : p.Prime) (res : p%24=7) (e : ℕ) : ¬p ∣ thabitNumber e := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two := two_half (p:=p) (by omega)
  have sign : J(3 | p)= -1 := by
    rw [jacobiSym.mod_right 3 (Nat.odd_iff.mpr (by omega))]; change J(3 | p%12)= -1; rw [show p%12=7 by omega]; norm_num
  have three : (3:ZMod p)^(p/2)= -1 := by simpa only [Int.cast_ofNat,sign,Int.cast_neg,Int.cast_one] using euler (p:=p) 3
  intro hit
  have lin := (centered (d:=p) (e:=e) (by decide : 0<3)).mp hit
  simp only [Nat.cast_ofNat] at lin
  have elevated := congrArg (fun z : ZMod p => z^(p/2)) lin
  simp only [mul_pow,pow_right_comm (2:ZMod p) e (p/2),two,three,one_pow,mul_one] at elevated
  have zero : (2:ZMod p)=0 := by linear_combination -elevated
  have small := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)); omega

#print axioms seed_23
#print axioms never_linear_7
end ThabitThirdPrimeTransfer
