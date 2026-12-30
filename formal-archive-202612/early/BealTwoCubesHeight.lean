import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BealTwoCubesHeightThree

namespace BealTwoCubesHeight

/-- If the ratio of two nth powers with consecutive or more distant positive
integer bases is at most 2^m, then n is at most m times the smaller base. -/
theorem ratio_bound {a t n m : ℕ} (ht : 0 < t) (lt : t < a)
    (near : a^n ≤ 2^m*t^n) : n ≤ m*t := by
  have twice : 2*t^t ≤ a^t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have bern := pow_add_mul_le_add_pow (Nat.zero_le (k+1)) (Nat.zero_le (2*(k+1)+1)) (k+1)
    have upper := Nat.pow_le_pow_left lt (k+1)
    simp only [Nat.add_sub_cancel, Nat.cast_id, mul_one] at bern
    apply le_trans _ (bern.trans upper)
    change 2*(k+1)^(k+1) ≤ (k+1)^(k+1)+(k+1)*(k+1)^k
    rw [pow_succ (k+1) k]
    exact le_of_eq (by ring)
  by_contra! bad
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le bad.le
  have wp : 0 < w := by omega
  have bulk : 2^m*t^(m*t) ≤ a^(m*t) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm t m] using Nat.pow_le_pow_left twice m
  have tail := Nat.pow_lt_pow_left lt wp.ne'
  have major := Nat.mul_lt_mul_of_le_of_lt bulk tail (Nat.pow_pos (Nat.zero_lt_of_lt lt))
  rw [hw,pow_add,pow_add] at near
  nlinarith only [major,near]

private theorem ordered {u v c n : ℕ} (hv : 0 < v) (hu : v ≤ u) (cop : u.Coprime v)
    (hn : 0 < n) (h3 : ¬ 3 ∣ c) (eqn : u^3+v^3 = c^n) :
    ∃ s t : ℕ, u+v = s^n ∧ c = s*t ∧ t < s^2 ∧ n ≤ 2*t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
  let u := v+d
  let l := u+v
  let f := v^2+v*d+d^2
  have prod : l*f = c^n := by
    calc l*f = (v+d)^3+v^3 := by dsimp [l,u,f]; ring
         _ = _ := eqn
  have cl : l.Coprime (u*v) :=
    (Nat.coprime_self_add_left.mpr cop.symm).mul_right (Nat.coprime_add_self_left.mpr cop)
  have shape : l^2 = f+3*(u*v) := by dsimp [l,u,f]; ring
  have cf : l.Coprime f := by
    apply Nat.coprime_of_dvd
    intro p hp pl pf
    have ps := pl.trans (dvd_pow_self l (by decide : 2 ≠ 0))
    have pt := (Nat.dvd_add_iff_right pf).mpr (shape ▸ ps)
    have p3 : p ∣ 3 := (hp.dvd_mul.mp pt).resolve_right
      (fun hd => (Nat.not_coprime_of_dvd_of_dvd hp.one_lt pl hd) cl)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp p3
    exact h3 (hp.dvd_of_dvd_pow (prod ▸ pl.trans (dvd_mul_right l f)))
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) (show IsUnit (Nat.gcd l f) by
    rw [cf.gcd_eq_one]; exact isUnit_one) prod
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) (show IsUnit (Nat.gcd f l) by
    rw [cf.symm.gcd_eq_one]; exact isUnit_one) (mul_comm l f ▸ prod)
  have cst : c = s*t := by
    apply Nat.pow_left_injective hn.ne'
    change c^n = (s*t)^n
    rw [mul_pow, ← hs, ← ht, prod]
  have reorder : (s^n)^2 = (s^2)^n := by simp only [← pow_mul, Nat.mul_comm n 2]
  have lt : t < s^2 := by
    apply (Nat.pow_lt_pow_iff_left hn.ne').mp
    rw [← reorder, ← ht, ← hs, shape]
    exact Nat.lt_add_of_pos_right (by dsimp [u]; positivity)
  have near : (s^2)^n ≤ 4*t^n := by
    rw [← reorder, ← ht, ← hs]
    dsimp [l,u,f]
    nlinarith only [Nat.zero_le (d^2)]
  have tpos : 0 < t := by
    by_contra! fail
    have : t = 0 := by omega
    simp [this,zero_pow hn.ne',f] at ht
    omega
  exact ⟨s,t,hs,cst,lt,ratio_bound (m := 2) tpos lt near⟩

/-- In a primitive sum of positive cubes, 3 ∤ c forces a size bound depending
only on the exponent of the power c^n. -/
theorem bound {u v c n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v) (hn : 0 < n)
    (h3 : ¬ 3 ∣ c) (eqn : u^3+v^3 = c^n) : n^3 < 8*c^2 := by
  have parts : ∃ s t : ℕ, c = s*t ∧ t < s^2 ∧ n ≤ 2*t := by
    rcases le_total v u with h | h
    · obtain ⟨s,t,_,rest⟩ := ordered hv h cop hn h3 eqn
      exact ⟨s,t,rest⟩
    · obtain ⟨s,t,_,rest⟩ := ordered hu h cop.symm hn h3 (add_comm (u^3) (v^3) ▸ eqn)
      exact ⟨s,t,rest⟩
  obtain ⟨s,t,rfl,lt,lower⟩ := parts
  have tp : 0 < t^2 := Nat.pow_pos (by omega)
  have strict := Nat.mul_lt_mul_of_pos_right lt tp
  have upper := Nat.pow_le_pow_left lower 3
  nlinarith only [strict,upper]

#print axioms bound

/-- Both possible 3-adic cases, without invoking a modular theorem. -/
theorem uniform_bound {u v c n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hn : 0 < n) (eqn : u^3+v^3 = c^n) : n^3 < 343*c^2 := by
  by_cases h3 : 3 ∣ c
  · obtain ⟨_,_,_,s,t,_,_,rfl,tp,lt,near⟩ :=
      BealTwoCubesHeightThree.decomposition hu hv cop h3 eqn
    have ub : 108*t^n ≤ 2^7*t^n := Nat.mul_le_mul_right _ (by decide)
    have lower := ratio_bound tp lt (near.trans ub)
    have strict := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := 2) tp)
    have upper := Nat.pow_le_pow_left lower 3
    nlinarith only [strict, upper]
  · exact (bound hu hv cop hn h3 eqn).trans_le (Nat.mul_le_mul_right _ (by decide : 8 ≤ 343))

/-- Numerical consequence for the range beyond Bennett–Bruni–Freitas Theorem 1.1. -/
theorem base_lower_bound {u v c n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hn : 10^9 < n) (eqn : u^3+v^3 = c^n) : 1707469444468 ≤ c := by
  have h := uniform_bound hu hv cop (by omega) eqn
  by_contra! small
  have lo := Nat.pow_le_pow_left (show 1000000001 ≤ n by omega) 3
  have hi := Nat.pow_le_pow_left (show c ≤ 1707469444467 by omega) 2
  omega

#print axioms uniform_bound
#print axioms base_lower_bound
end BealTwoCubesHeight
