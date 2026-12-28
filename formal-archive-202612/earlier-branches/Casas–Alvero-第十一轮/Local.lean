import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

namespace CASeparation

theorem separation {R : Type*} [MonoidWithZero R] [Nontrivial R] [NoZeroDivisors R]
    (F : R → R) (a b : R) (n : ℕ)
    (h : F a = a^n) (j : F b = 0) (u : a ≠ 0) : a ≠ b := by
  intro e
  subst b
  exact pow_ne_zero n u (h.symm.trans j)

theorem smallRadius (u : ℚ) (a : 0≤u) (h : u≤1) (m : ℕ) :
    1-u^2 ≤ 1-u^(2+m) := by
  rw [pow_add]
  have h1 : u^m ≤ 1 := pow_le_one₀ a h
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg u)]

theorem largeRadius (u : ℚ) (h : 1≤u) (m : ℕ) :
    (u^2-1)*u^m ≤ u^(2+m)-1 := by
  rw [pow_add]
  linarith [one_le_pow₀ h (n:=m)]

theorem realGap (g h : ℚ) (hh : 0<h) (e : (g-2)*h ≤ 0) : g≤2 := by
  nlinarith

theorem span (a b c M : ℤ) (ha : c-a≤M) (hb : b-c≤M) : b-a≤2*M := by omega

theorem heightDivision (g h C L d : ℚ) (hh : 0<h) (hl : 0≤L) (hc : 0≤C)
    (lo : 1≤32*d^2*h) (up : g*h ≤ L+4*C*(h+4)*L) :
    g ≤ (32*d^2+4*C*(1+128*d^2))*L := by
  apply le_of_mul_le_mul_right _ hh
  linarith [mul_le_mul_of_nonneg_right lo hl,
    mul_le_mul_of_nonneg_right lo (mul_nonneg hc hl)]

theorem squared (g a w d : ℚ) (hg : 0<g) (e : g ≤ w*a)
    (b : a^2 ≤ 8*g*d^2) : g ≤ 8*d^2*w^2 := by
  apply le_of_mul_le_mul_right _ hg
  have c : g^2 ≤ (w*a)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg w)]

#print axioms separation
#print axioms smallRadius
#print axioms largeRadius
#print axioms realGap
#print axioms span
#print axioms heightDivision
#print axioms squared
end CASeparation
