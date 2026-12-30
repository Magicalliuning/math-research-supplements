import ThabitPrimeIndexTransport
import Mathlib.Data.Nat.Factorization.PrimePow

/-! For a small coefficient, the minus form cannot be a proper power once the exponent is large. -/
namespace ThabitNoProperPowers
open ThabitRoughComposite (tripleAt)

private theorem odd_quotient {x : ℕ} (hx : Odd x) (j : ℕ) :
    ∃ v : ℕ, x^(2*j+1)+1=(x+1)*(2*v+1) := by
  obtain ⟨s,rfl⟩ := hx
  induction j with
  | zero => exact ⟨0,by ring⟩
  | succ j ih =>
    obtain ⟨v,h⟩ := ih
    let x := 2*s+1
    change x^(2*j+1)+1=(x+1)*(2*v+1) at h
    refine ⟨v+x^(2*j+1)*s,?_⟩
    change x^(2*(j+1)+1)+1=(x+1)*(2*(v+x^(2*j+1)*s)+1)
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    calc x^(2*j+1)*x^2+1 = (x^(2*j+1)+1)+(x+1)*(2*x^(2*j+1)*s) := by dsimp [x]; ring
         _ = _ := by rw [h]; ring

/-- If `2^e` divides `x^k+1` for odd `x,k`, then it divides `x+1`. -/
private theorem two_power {e k x : ℕ} (oddX : Odd x) (oddK : Odd k) (dv : 2^e∣x^k+1) : 2^e∣x+1 := by
  obtain ⟨j,rfl⟩ := oddK
  obtain ⟨v,eq⟩ := odd_quotient oddX j
  rw [eq] at dv
  have odd : Odd (2*v+1) := ⟨v,rfl⟩
  exact (odd.coprime_two_left.pow_left e).dvd_of_dvd_mul_right dv

private theorem square_ne_three (x : ℕ) : x^2%4≠3 := by
  have h := (Nat.mod_modEq x 4).pow 2
  change (x%4)^2%4=x^2%4 at h; rw [←h]
  have m := Nat.mod_lt x (by decide : 0<4)
  generalize x%4=r at m ⊢; interval_cases r <;> decide

theorem exclude {a e x k : ℕ} (coef : 0 < a) (small : a≤9) (exp : 5 ≤ e) (proper : 2 ≤ k) :
    x^k ≠ a*2^e-1 := by
  intro eq
  have pos := Nat.mul_pos coef (Nat.two_pow_pos e)
  have orig : x^k+1=a*2^e := by omega
  have div4 : 4∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 2≤e)) a
  have rem := Nat.mod_eq_zero_of_dvd div4
  have oddX : Odd x := by
    rw [Nat.odd_iff]; by_contra! no
    have even : 2∣x := by omega
    have ed := even.trans (dvd_pow_self x (by omega : k≠0)); omega
  have oddK : Odd k := by
    rw [Nat.odd_iff]; by_contra! no
    have twice : k=k/2*2 := by omega
    have sq := square_ne_three (x^(k/2)); rw [←pow_mul,←twice] at sq; omega
  have smallbase := two_power oddX oddK (show 2^e∣x^k+1 by rw [orig]; exact dvd_mul_left ..)
  have le := Nat.le_of_dvd (by omega : 0<x+1) smallbase
  have siz : 32≤2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) exp
  have xs : x^2≤x^k := Nat.pow_le_pow_right (by omega : 0 < x) proper
  have top := Nat.mul_le_mul small le
  nlinarith only [orig,top,xs,show 30≤x by omega,Nat.mul_self_le_mul_self (show 15≤x by omega)]

theorem member_iff {n : ℕ} (hn : 7<n) (i : Fin 3) : (tripleAt n i).Prime ↔ (tripleAt n i).primeFactors.card=1 := by
  rw [←isPrimePow_iff_card_primeFactors_eq_one,isPrimePow_nat_iff]
  refine ⟨fun h => ⟨_,1,h,by decide,pow_one _⟩,?_⟩
  rintro ⟨p,k,hp,hk,h⟩
  by_cases one : k=1
  · rw [one,pow_one] at h; exact h ▸ hp
  · exfalso
    fin_cases i
    · exact exclude (by decide : 0<3) (by decide) (by omega : 5≤n-1) (by omega) h
    · exact exclude (by decide : 0<3) (by decide) (by omega : 5≤n) (by omega) h
    · exact exclude (by decide : 0<9) (by decide) (by omega : 5≤2*n-1) (by omega) h

#print axioms exclude
#print axioms member_iff
end ThabitNoProperPowers
