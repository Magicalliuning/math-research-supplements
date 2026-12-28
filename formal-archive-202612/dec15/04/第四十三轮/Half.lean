import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic
namespace Half43
variable {K : Type} [Field K]

theorem shift_sign (i : K) (hi : i*i = -1) : -1/i = i := by
  have hn : i ≠ 0 := by
    intro he
    rw [he, zero_mul] at hi
    exact neg_ne_zero.mpr one_ne_zero hi.symm
  exact (div_eq_iff hn).mpr hi.symm

theorem quartic_axis (a b c : K) (h5 : (5 : K)=0)
    (h4 : a*a+2*c=0) (h3 : 2*a*b=0) :
    c=2*a^2 ∧ a*b=0 := by
  constructor
  · linear_combination 3*h4-(a^2+c)*h5
  · linear_combination 3*h3-a*b*h5

theorem quadratic_cross (a b : K) (h5 : (5:K)=0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    3*a^2*b ≠ 0 := by
  have h3 : (3:K) ≠ 0 := by
    intro he
    have hx : (1:K)=0 := by linear_combination 2*he-h5
    exact one_ne_zero hx
  exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ ha)) hb

theorem t_two (p d e : K) (hp : 2*p*e+2*d^2=0) :
    2*(p*e-d^2)= -4*d^2 := by
  linear_combination hp

theorem triple_root (c r l : K) (hr : r ≠ 0)
    (h : 3*c*l = -r) : 3*c*l^2 ≠ 0 := by
  have h' : 3*c*l ≠ 0 := by rw [h]; exact neg_ne_zero.mpr hr
  have hl : l ≠ 0 := fun he => h' (by rw [he, mul_zero])
  rw [pow_two, ← mul_assoc]
  exact mul_ne_zero h' hl

theorem odd_st (a b c d : K) (h5 : (5:K)=0)
    (hx : 2*c+a*b=0) (hy : 3*d=0) : c=2*a*b ∧ d=0 := by
  constructor
  · linear_combination 3*hx-(a*b+c)*h5
  · linear_combination 2*hy-d*h5

theorem odd_st_back (a b : K) (h5 : (5:K)=0) :
    2*(2*a*b)+a*b=0 ∧ 4*(2*a*b)+2*a*b=0 := by
  constructor
  · linear_combination a*b*h5
  · linear_combination 2*a*b*h5

theorem interval (h k : ℤ) (hh : 0 < h) (hl : h ≤ 8)
    (hb : h ≠ 8) (ht : h=4*k ∨ h=2+4*k) :
    h=2 ∨ h=4 ∨ h=6 := by omega

theorem six (h k : ℤ) (hh : 6 ≤ h) (hl : h < 8)
    (ht : h=4*k ∨ h=2+4*k) : h=6 ∧ h=2+4*k := by omega

#print axioms shift_sign
#print axioms quartic_axis
#print axioms quadratic_cross
#print axioms t_two
#print axioms triple_root
#print axioms odd_st
#print axioms odd_st_back
#print axioms interval
#print axioms six
end Half43
