import ThabitThirdPrimeTransfer
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction

/-! The residue of the third entry forces either a linear divisor at an explicit
index or two distinct third-entry prime factors from specified residue classes. -/
namespace ThabitThirdFactorAlternatives
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)

private theorem residue {m : ℕ} (hm : 2 ≤ m) : third m % 24=23 := by
  obtain ⟨k,hk⟩ := (Nat.pow_dvd_pow 2 (by omega : 3≤2*m-1) : 8∣2^(2*m-1))
  unfold third; have := Nat.two_pow_pos (2*m-1); omega

private theorem split {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (div : p ∣ third m) :
    p%24=1 ∨ p%24=7 ∨ p%24=17 ∨ p%24=23 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have r := residue hm
  have ne2 : p≠2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd div; omega
  have ne3 : p≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd div; omega
  have nod3 : ¬3∣p := by intro h; exact ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  have id : (3*2^m)^2=2*(third m+1) := by
    unfold third; rw [Nat.sub_add_cancel (by have := Nat.two_pow_pos (2*m-1); omega),mul_pow,←pow_mul,show m*2=(2*m-1)+1 by omega,pow_succ]; ring
  have lift := congrArg (fun z : ℕ => (z:ZMod p)) id
  push_cast at lift
  rw [(ZMod.natCast_eq_zero_iff ..).mpr div,zero_add,mul_one] at lift
  have h8 := (ZMod.exists_sq_eq_two_iff ne2).mp ⟨(3:ZMod p)*2^m,by simpa [pow_two] using lift.symm⟩
  omega

private theorem pick {r k : ℕ} (pos : 0 < r) (diff : ¬r≡1 [MOD k]) :
    ∃ p, p.Prime ∧ p∣r ∧ ¬p≡1 [MOD k] := by
  by_contra! all
  apply diff
  clear diff
  induction r using induction_on_primes with
  | zero => omega
  | one => rfl
  | prime_mul p a prime ih =>
    have hp := all p prime (dvd_mul_right ..)
    have ha := ih (Nat.pos_of_mul_pos_left pos) (fun q hq h => all q hq (dvd_mul_of_dvd_right h p))
    simpa using hp.mul ha

/-- The second alternative provides two distinct proper factors. The first
specifies the linear entry divisible by the selected prime. -/
theorem alternatives {m : ℕ} (hm : 2 ≤ m) :
    (∃ p, p.Prime ∧ p∣third m ∧ p%24=23 ∧ p∣thabitNumber (m+(p-3)/4)) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p∣third m ∧ q∣third m ∧ p%24=7 ∧ q%24=17) := by
  by_cases h : ∃ p, p.Prime ∧ p∣third m ∧ p%24=23
  · obtain ⟨p,pr,dv,cl⟩ := h; exact Or.inl ⟨p,pr,dv,cl,ThabitThirdPrimeTransfer.seed_23 pr cl (by omega) dv⟩
  have r := residue hm
  have pos : 0 < third m := by omega
  obtain ⟨p,hp,dp,np⟩ := pick pos (k:=8) (by change ¬third m%8=1%8; omega)
  obtain ⟨q,hq,dq,nq⟩ := pick pos (k:=3) (by change ¬third m%3=1%3; omega)
  have p23 : p%24≠23 := fun eq => h ⟨p,hp,dp,eq⟩
  have q23 : q%24≠23 := fun eq => h ⟨q,hq,dq,eq⟩
  have cp := split hm hp dp
  have cq := split hm hq dq
  change ¬p%8=1%8 at np
  change ¬q%3=1%3 at nq
  exact Or.inr ⟨p,q,hp,hq,dp,dq,by omega,by omega⟩

/-- Every third-entry prime divisor in the class 23 yields a proper linear
factor, and excludes both adjacent candidate positions containing that entry. -/
theorem exclusions_from_23 {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (dv : p∣third m)
    (cl : p%24=23) : let e := m+(p-3)/4
    ¬ThabitIntervalSieve.Triple e ∧ ¬ThabitIntervalSieve.Triple (e+1) := by
  let j := (p-3)/4
  have small : j<2^j := Nat.lt_two_pow_self
  have four : (4:ℕ)≤2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have bound : p<thabitNumber (m+j) := by
    unfold thabitNumber; rw [pow_add]
    have mag := Nat.mul_le_mul_right (2^j) four
    dsimp [j] at *; omega
  have composite := Nat.not_prime_of_dvd_of_lt (ThabitThirdPrimeTransfer.seed_23 hp cl (by omega) dv) hp.one_lt bound
  exact ⟨fun h => composite h.2.1,fun h => composite (by simpa using h.1)⟩

#print axioms exclusions_from_23
#print axioms alternatives
end ThabitThirdFactorAlternatives
