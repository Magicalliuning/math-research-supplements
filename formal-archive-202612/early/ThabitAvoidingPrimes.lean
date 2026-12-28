import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! For arbitrarily large primes, neither 3 nor 9 times a power of 2 equals 1 modulo the prime.
The norm polynomial constructs a fourth root of 2 and a square root of -1. A prime factor
that is 2 modulo 3 admits no nontrivial cube root of unity, which rules out a square root of 3. -/
namespace ThabitAvoidingPrimes

private def normPolynomial (u : ℕ) : ℕ := u^8 + 4*u^6 + 2*u^4 + 28*u^2 + 1

private theorem roots {p : ℕ} [Fact p.Prime] (hp : 3 < p) {u : ZMod p}
    (h : u^8 + 4*u^6 + 2*u^4 + 28*u^2 + 1 = 0) :
    ∃ i t : ZMod p, i^2 = -1 ∧ t^4 = 2 := by
  let A := u^4 - 6*u^2 - 1
  let B := 4*u*(1-u^2)
  have hab : A^2+B^2=0 := by dsimp [A,B]; linear_combination h
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hthree : (3 : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hb : B ≠ 0 := by
    intro hb
    have ha : A=0 := by simpa [hb] using hab
    dsimp [B] at hb
    have four : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p)=2*2 by ring]; exact mul_ne_zero htwo htwo
    rcases mul_eq_zero.mp hb with hz|hz
    · have hu := (mul_eq_zero.mp hz).resolve_left four
      simp [A,hu] at ha
    · have hu : u^2=1 := by linear_combination -hz
      have hu4 : u^4=1 := by rw [show u^4=(u^2)^2 by ring,hu]; norm_num
      have hz6 : (2 : ZMod p)*3=0 := by dsimp [A] at ha; rw [hu4,hu] at ha; linear_combination -ha
      exact (mul_ne_zero htwo hthree) hz6
  let i := A/B
  have hi : i^2 = -1 := by dsimp [i]; field_simp; linear_combination hab
  have bi : B*i=A := by dsimp [i]; field_simp
  refine ⟨i,u+i,hi,?_⟩
  dsimp [A,B] at bi
  linear_combination (6*u^2+4*u*i+i^2-1)*hi - bi

private theorem nonsquare {p : ℕ} [Fact p.Prime] (hp : 3<p) (hr : p%3=2)
    {i : ZMod p} (hi : i^2= -1) (s : ZMod p) : s^2 ≠ 3 := by
  intro hs
  have two : (2 : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let w := (s*i-1)/2
  have hw : w^2+w+1=0 := by
    dsimp [w]; field_simp; linear_combination i^2*hs + 3*hi
  have cube : w^3=1 := by linear_combination (w-1)*hw
  have nonzero : w≠0 := by intro h; simp [h] at cube
  have fermat := ZMod.pow_card_sub_one_eq_one nonzero
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul,cube,one_pow,one_mul] at fermat
  rw [fermat] at hw
  exact three (by linear_combination hw)

private theorem avoid {p : ℕ} [Fact p.Prime] {i t : ZMod p} (hi : i^2= -1) (ht : t^4=2)
    (ns : ∀ s : ZMod p, s^2≠3) (e : ℕ) :
    ¬p ∣ 3*2^e-1 ∧ ¬p ∣ 9*2^e-1 := by
  let w := t^e
  have hw : w^4=(2:ZMod p)^e := by dsimp [w]; rw [←pow_mul,Nat.mul_comm,pow_mul,ht]
  constructor
  · intro h
    have hle : 1 ≤ 3*2^e := Nat.succ_le_of_lt (by positivity)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast [Nat.cast_sub hle] at hz
    rw [←hw] at hz
    exact ns (3*w^2) (by linear_combination 3*hz)
  · intro h
    have hle : 1 ≤ 9*2^e := Nat.succ_le_of_lt (by positivity)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast [Nat.cast_sub hle] at hz
    rw [←hw] at hz
    have fac : (3*w^2-1)*(3*w^2+1)=0 := by linear_combination hz
    rcases mul_eq_zero.mp fac with plus|minus
    · exact ns (3*w) (by linear_combination 3*plus)
    · exact ns (i*(3*w)) (by linear_combination 9*w^2*hi - 3*minus)

private theorem primeFactorTwoModThree (n : ℕ) (hn : n%3=2) :
    ∃ p, p.Prime ∧ p%3=2 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,hn,dvd_rfl⟩
  | mul a b ha hb =>
    have cases : a%3=2 ∨ b%3=2 := by
      rw [Nat.mul_mod] at hn
      have al := Nat.mod_lt a (by decide : 0<3)
      have bl := Nat.mod_lt b (by decide : 0<3)
      by_contra! bad
      rcases (show a%3=0 ∨ a%3=1 by omega) with h|h
      · simp [h] at hn
      · simp [h] at hn; omega
    rcases cases with h|h
    · obtain ⟨p,pr,r,d⟩ := ha h; exact ⟨p,pr,r,dvd_mul_of_dvd_left d b⟩
    · obtain ⟨p,pr,r,d⟩ := hb h; exact ⟨p,pr,r,dvd_mul_of_dvd_right d a⟩

private theorem multiple (N : ℕ) : ∃ u : ℕ, u%9=4 ∧ ∀ p≤N, p%3=2 → p∣u := by
  induction N with
  | zero => exact ⟨4,rfl,by intro p h r; omega⟩
  | succ N ih =>
    obtain ⟨u,hu,hp⟩ := ih
    by_cases h : (N+1)%3=2
    · let j := N+1
      have hj : j%3=2 := h
      have r : j^6%9=1 := by
        rw [Nat.pow_mod]
        rcases (show j%9=2 ∨ j%9=5 ∨ j%9=8 by omega) with a|a|a <;> rw [a]
      refine ⟨u*j^6,by rw [Nat.mul_mod,hu,r],?_⟩
      intro p hle hr
      by_cases he : p=j
      · subst p; exact dvd_mul_of_dvd_right (dvd_pow_self j (by decide : 6≠0)) u
      · exact dvd_mul_of_dvd_left (hp p (by dsimp [j] at he; omega) hr) _
    · exact ⟨u,hu,fun p hle hr => hp p (by by_contra! hn; exact h ((show p=N+1 by omega) ▸ hr)) hr⟩

/-- Arbitrarily large primes avoid both exponential sequences for every nonnegative exponent. -/
theorem arbitrarily_large (N : ℕ) : ∃ p>N, p.Prime ∧ p%3=2 ∧
    ∀ e : ℕ, ¬p ∣ 3*2^e-1 ∧ ¬p ∣ 9*2^e-1 := by
  obtain ⟨u,hu,small⟩ := multiple (max N 3)
  have residue : normPolynomial u % 27 = 18 := by
    obtain ⟨k,hk⟩ : ∃ k, u=9*k+4 := ⟨u/9,by omega⟩
    rw [hk]; unfold normPolynomial; ring_nf; omega
  obtain ⟨p,hp,hr,hd⟩ := primeFactorTwoModThree (normPolynomial u / 9) (by omega)
  have hd' : p ∣ normPolynomial u := by
    have size : normPolynomial u = 9*(normPolynomial u/9) := by omega
    exact size ▸ dvd_mul_of_dvd_right hd 9
  let _ : Fact p.Prime := ⟨hp⟩
  have hpoly := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  simp only [normPolynomial,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hpoly
  have large : max N 3 < p := by
    by_contra! smallp
    have hu0 := (ZMod.natCast_eq_zero_iff _ _).mpr (small p smallp hr)
    simp [hu0] at hpoly
  have gt : 3<p := by omega
  obtain ⟨i,t,hi,ht⟩ := roots gt hpoly
  exact ⟨p,by omega,hp,hr,avoid hi ht (nonsquare gt hr hi)⟩

/-- The same prime misses the entire product for every positive Thābit exponent. -/
theorem misses_every_triple (N : ℕ) : ∃ p>N, p.Prime ∧ ∀ n : ℕ,
    ¬p ∣ ((3*2^(n-1)-1)*(3*2^n-1))*(9*2^(2*n-1)-1) := by
  obtain ⟨p,large,hp,_,h⟩ := arbitrarily_large N
  refine ⟨p,large,hp,fun n div => ?_⟩
  rcases hp.dvd_mul.mp div with h12|h3
  · exact (hp.dvd_mul.mp h12).elim (h (n-1)).1 (h n).1
  · exact (h (2*n-1)).2 h3

#print axioms misses_every_triple
#print axioms arbitrarily_large
end ThabitAvoidingPrimes
