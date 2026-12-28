import ThabitShiftedPrimePeriod
import ThabitJacobiEscape
import Mathlib.Data.Nat.Factorization.Induction

/-! Exact quadratic characters of smooth odd bases on the shifted-prime period progression. -/
namespace ThabitSmoothCharacters
open scoped NumberTheorySymbols
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)
open ThabitShiftedPrimePeriod (period)

private theorem flip {a s : ℕ} (ha : Odd a) (hs : s%4=3) :
    J((a:ℤ) | s) = J(-(s:ℤ) | a) := by
  rw [jacobiSym.neg _ ha]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul]
    exact jacobiSym.quadratic_reciprocity_three_mod_four h hs

private theorem scale {a : ℕ} {t u v : ℤ} (ht : J(t | a)=1)
    (eq : (t:ZMod a)*(u:ZMod a)=(v:ZMod a)) : J(u | a)=J(v | a) := by
  have e : ((t*u : ℤ) : ZMod a) = (v:ZMod a) := by push_cast; exact eq
  have jc := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' ..).mp e)
  rwa [jacobiSym.mul_left,ht,one_mul] at jc

private theorem mod_four {c e : ℕ} (hc : 0<c) (he : 2≤e) : (c*2^e-1)%4=3 := by
  have hd : 4 ∣ (2:ℕ)^e := Nat.pow_dvd_pow 2 he
  have := dvd_mul_of_dvd_right hd c
  have := Nat.mul_pos hc (Nat.two_pow_pos e)
  omega

def pattern (n a : ℕ) := J((a:ℤ) | thabitNumber (n-1))=1 ∧
    J((a:ℤ) | thabitNumber n)=J(-2 | a) ∧ J((a:ℤ) | third n)=J(-2 | a)

private theorem prime_case {k n l : ℕ} (hn : 7<n) (per : period k ∣ n+1)
    (prime : l.Prime) (odd : Odd l) (small : l≤k) : pattern n l := by
  let p := thabitNumber (n-1); let q := thabitNumber n; let r := third n
  have hp : p%4=3 := mod_four (by decide : 0<3) (by omega : 2≤n-1)
  have hq : q%4=3 := mod_four (by decide : 0<3) (by omega : 2≤n)
  have hr : r%4=3 := mod_four (by decide : 0<9) (by omega : 2≤2*n-1)
  obtain ⟨j,hh⟩ := (ThabitShiftedPrimePeriod.predecessor_dvd prime small).trans per
  have power := (Nat.ModEq.pow_totient odd.coprime_two_left).pow j
  rw [Nat.totient_prime prime,one_pow,←pow_mul,←hh] at power
  have z : (2:ZMod l)^(n+1)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr power
  let x := (2:ZMod l)^(n-1)
  have four : 4*x=1 := by rw [show n+1=(n-1)+2 by omega,pow_add] at z; dsimp [x]; linear_combination z
  have pv : (p:ZMod l)=3*x-1 := by
    dsimp [p,thabitNumber,x]; rw [Nat.cast_sub (by have := Nat.two_pow_pos (n-1); omega)]; push_cast; rfl
  have qv : (q:ZMod l)=6*x-1 := by
    dsimp [q,thabitNumber]; rw [Nat.cast_sub (by have := Nat.two_pow_pos n; omega)]; push_cast
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    dsimp [x]; ring
  have rv : (r:ZMod l)=18*x^2-1 := by
    dsimp [r,third]; rw [Nat.cast_sub (by have := Nat.two_pow_pos (2*n-1); omega)]; push_cast
    rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]; dsimp [x]; ring
  have j4 := jacobiSym.at_four odd
  have j16 : J(16 | l)=1 := by rw [show (16:ℤ)=4*4 by decide,jacobiSym.mul_left,j4,one_mul]
  change J((l:ℤ) | p)=1 ∧ J((l:ℤ) | q)=_ ∧ J((l:ℤ) | r)=_
  rw [flip odd hp,flip odd hq,flip odd hr]
  refine ⟨?_,?_,?_⟩
  · have eq : J(-(p:ℤ) | l)=J(1 | l) := scale j4 (by push_cast; rw [pv]; linear_combination -3*four)
    simpa using eq
  · apply scale j4; push_cast; rw [qv]; linear_combination -6*four
  · apply scale j16; push_cast; rw [rv]; linear_combination -18*(4*x+1)*four

/-- The base may be arbitrarily large if all its prime factors lie below the cutoff. -/
theorem smooth {k n : ℕ} (hn : 7<n) (per : period k ∣ n+1) (a : ℕ)
    (odd : Odd a) (small : ∀ l, l.Prime → l ∣ a → l≤k) : pattern n a := by
  induction a using induction_on_primes with
  | zero => simp at odd
  | one => simp [pattern]
  | prime_mul p a hp ih =>
    have op : Odd p := (Nat.odd_mul.mp odd).1
    have oa : Odd a := (Nat.odd_mul.mp odd).2
    obtain ⟨h1,h2,h3⟩ := prime_case hn per hp op (small p hp (dvd_mul_right ..))
    obtain ⟨j1,j2,j3⟩ := ih oa (fun l hl hd => small l hl (dvd_mul_of_dvd_right hd p))
    simp only [pattern,Nat.cast_mul,jacobiSym.mul_left,h1,h2,h3,j1,j2,j3,one_mul,
      jacobiSym.mul_right' (-2) hp.ne_zero oa.pos.ne',and_self]

#print axioms smooth
end ThabitSmoothCharacters
