import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace Unequal53

variable {K : Type} [Field K]

theorem closure (u v w x y l m b : K) :
    l*(w*(1+u*x+v*y+w*x*y)-(u+w*y)*(v+w*x)) -
    (m*(w*(1+u*x+v*y+w*x*y)-(v+w*x)*(u+w*y))-b*(u+w*y)) =
    b*(u+w*y) - (m-l)*(w-u*v) := by ring

theorem mixed (c z u v : K) (hc : c ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    c*z*u^5*v^4 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero hc hz) (pow_ne_zero 5 hu)) (pow_ne_zero 4 hv)

theorem first_errors (e r s y : ℤ) (hr : 0 < r) (hy : r ≤ y) (hs : y ≤ s)
    (hs' : 3*s ≤ e) :
    let t := s-y
    0 ≤ e-3*s ∧ t ≤ e-r-2*s ∧ 2*t ≤ e-s-2*y ∧
    3*t ≤ e-3*y ∧ 4*t ≤ e+s-4*y ∧ 2*t < 2*e+s-5*y ∧ 2*t < 4*e-r-8*y := by
  dsimp
  omega

theorem pure_axis (e r s : ℤ) (hr : 0 < r) (hs : r < s) (h : 3*s ≤ e) :
    0 < 2*e+r-5*s ∧ 0 < 4*e-9*s ∧ r-s ≤ e+r-4*s ∧
    0 < e+2*r-3*s ∧ 0 ≤ e-3*s ∧ 0 < 2*e-3*(r+s) := by
  omega

theorem control (e r s a b : ℤ) (hr : e < 5*r) (hs : r < s) (h : 3*s ≤ e)
    (ha : 0 ≤ a) (ha' : a ≤ r+s) (hb : 0 ≤ b) (hb' : b ≤ 2*s) :
    -s ≤ a-r ∧ a-r ≤ s ∧ -s ≤ b-s ∧ b-s ≤ s ∧
    max a b < 5*r ∧ 0 < 4*e-3*r-9*s ∧ 0 < 12*e-6*(r+s)-8*s := by
  omega

theorem endpoint (e r s : ℤ) (hr : e < 5*r) (hs : e < 3*s) :
    98*e < 15*(6*e+r+s) := by omega

#print axioms closure
#print axioms mixed
#print axioms first_errors
#print axioms pure_axis
#print axioms control
#print axioms endpoint
end Unequal53
