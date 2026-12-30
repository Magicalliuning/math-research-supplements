import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace VisibleOrder

theorem shiftedBound (j l E a : ℝ) (h : l+1 ≤ j) (e : 1 ≤ E)
    (k : a ≤ l*E) : 0 < j*E-a := by
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ E by linarith)]

theorem negativeLoss (j l E a : ℝ) (h : l+2 ≤ j) (e : 1 ≤ E)
    (k : a ≤ l*E) : 0 < j*E-1-a := by
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ E by linarith)]

theorem visibleRange (r s : ℤ) (hr : r ≤ 2) (hs : 0 ≤ s) (h : s < r) :
    r-s=1 ∨ r-s=2 := by omega

theorem ratios (x : ℝ) (hx : x<1)
    (h : x/(1-x)=1 ∨ x/(1-x)=2) : x=1/2 ∨ x=2/3 := by
  have hn : 1-x ≠ 0 := by linarith
  rcases h with h|h
  · left
    have hh := (div_eq_iff hn).mp h
    linarith
  · right
    have hh := (div_eq_iff hn).mp h
    linarith

variable {K : Type*} [Field K]

theorem logDerivative (a b c u v w x y : K)
    (p : a+u*b=0) (q : c+v*b+u*w=0)
    (r : x*v=y*u) :
    x*(c*b-a*w)=y*(a*b) := by
  linear_combination x*b*q - b^2*r - (x*w+y*b)*p

theorem residueOrder (a b r s x : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (eq : r*a*b-a*(s*b)=x*(a*b)) : x=r-s := by
  have hh : (x-(r-s))*(a*b)=0 := by linear_combination -eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero ha hb))

theorem visibility (a b r t p s : K)
    (h : r+a*s=p) (j : r+b*s=t) (k : p ≠ t) : s ≠ 0 := by
  intro hs
  apply k
  rw [hs, mul_zero, add_zero] at h j
  exact h.symm.trans j

theorem second (a b x y z w : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0)
    (h : x*(w+a*y)/z=x*(w+b*y)/z) : a=b := by
  have hh := (div_left_inj' hz).mp h
  have hk := mul_left_cancel₀ hx hh
  exact mul_right_cancel₀ hy (add_left_cancel hk)

theorem slope (x y z w r a b c m t : K) (hx : x ≠ 0)
    (h : y+a*z=r*t*(w+m*r)/x)
    (j : y+b*z=r*t*(w+c*r)/x) :
    x*(a-b)*z=r^2*t*(m-c) := by
  have h1 := (eq_div_iff hx).mp h
  have h2 := (eq_div_iff hx).mp j
  linear_combination h1-h2

theorem cleanTail (z : K) (n m f j : ℤ) (h : z ≠ 0) :
    z^(m-f)*z^(j-m)=z^(j-f) ∧ z^(m-f)*z^(n-m)=z^(n-f) := by
  constructor <;> rw [← zpow_add₀ h] <;> congr 1 <;> omega

end VisibleOrder
#print axioms VisibleOrder.shiftedBound
#print axioms VisibleOrder.negativeLoss
#print axioms VisibleOrder.visibleRange
#print axioms VisibleOrder.ratios
#print axioms VisibleOrder.logDerivative
#print axioms VisibleOrder.residueOrder
#print axioms VisibleOrder.visibility
#print axioms VisibleOrder.second
#print axioms VisibleOrder.slope
#print axioms VisibleOrder.cleanTail
