import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace Cross52

variable {K : Type} [Field K] (h5 : (5:K)=0)

include h5 in
theorem regular (u : K) (hu : u ≠ 0) : -3*u^6 ≠ 0 := by
  have h3 : (3:K) ≠ 0 := by
    intro h
    have hh : (1:K) = 0 := by linear_combination 2*h-h5
    exact one_ne_zero hh
  exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 6 hu)

theorem pole (c u : K) (hc : c ≠ 0) (hu : u ≠ 0) : c^2*u^6 ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 6 hu)

theorem paired (d f : K) (hd : d ≠ 0) (hf : f ≠ 0) : (d*f)^2 ≠ 0 :=
  pow_ne_zero 2 (mul_ne_zero hd hf)

include h5 in
theorem linear_cancel (p m r t : K) :
    -t*p + t*((p+r+m)+(p-r-m))/2 = 0 := by
  have two : (2:K) ≠ 0 := by
    intro h
    have hh : (1:K) = 0 := by linear_combination 3*h-h5
    exact one_ne_zero hh
  apply (mul_right_cancel₀ two)
  rw [add_mul, div_mul_cancel₀ _ two]
  ring

theorem weights (e b k : ℤ) (hb : 0 < b) (h : 3*b ≤ e) (hk : 0 ≤ k) :
    0 ≤ 4*e - 12*b ∧ 0 ≤ 5*(4*e-13*b+k+b)-k ∧
    0 < 8*e-22*b ∧ 0 < 12*e-24*b ∧ 0 < 12*e-20*b ∧ 0 < 4*e-10*b := by
  omega

theorem aliases (e b : ℤ) (hb : 0 < b) (h : 3*b ≤ e) :
    0 < 4*e-6*b ∧ 4*e-6*b ≤ 10*e-8*b ∧ 4*e-6*b ≤ 8*e-10*b ∧
    0 < 4*e-6*b+(4*e-16*b) := by
  omega

theorem low_pair (e b j : ℤ) (hb : 0 < b) (h : 3*b ≤ e) (hj : j ≤ 2*b) :
    0 < 4*e-8*b-j ∧ 0 ≤ (4*e-8*b-j)+(4*e-16*b+j) := by
  omega

theorem high_pair (e b i j t : ℤ) (h : 3*b ≤ e) (hb : 0 < b) (ht : -8*b ≤ t) :
    0 < (4*e-8*b+i)+(4*e-8*b+j)+(4*e+t-i-j) := by
  omega

#print axioms regular
#print axioms pole
#print axioms paired
#print axioms linear_cancel
#print axioms weights
#print axioms aliases
#print axioms low_pair
#print axioms high_pair
end Cross52
