import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
namespace Window50

variable {K : Type} [Field K] (h5 : (5:K)=0)

-- All bounds are multiplied by the common denominator e.
theorem gaps (e a b : ℤ) (ha' : a ≤ b)
    (hs : b < 3*a) (hb : 5*b ≤ e) :
    let D := 2*b
    let t := D-2*a
    0 ≤ t ∧ 0 < e-3*D+3*a ∧ t < e-2*D+a ∧
    t < e-D-a ∧ t < e-3*a ∧ t ≤ e+D-7*a ∧
    t < 2*e+D-8*a ∧ t < 4*e-8*a ∧ -2*a < e+D-5*a := by
  dsimp
  omega

theorem propagate (e a D : ℤ) (h : 2*a ≤ D) :
    e+2*a ≤ e+D ∧ e-D+3*a ≤ e+a ∧
    e-2*D+4*a ≤ e-D+2*a ∧ e-2*D+a ≤ e-D-a ∧ e-D-a ≤ e-3*a := by
  omega

theorem first_row (x y u v w m n l r : K) :
    (u*x+v*y)*w*(r-l)-u*r*w*x-w*y*n+v*l*w*y+w*x*m =
       w*(m-l*u)*x-w*(n-r*v)*y := by ring

include h5 in
theorem edge (u w l d : K) :
    u^4*(8*(l*u+d)*l*w-2*u*w)+4*u^3*w*(4*(l*u+d)^2-u^2) =
    (4*l^2-1)*u^5*w+16*u^3*w*d^2 := by
  linear_combination (4*l^2*u^5*w-u^5*w+8*l*u^4*w*d)*h5

theorem sign (x : K) (hx : x ≠ 0) (h : x= -x) (h2 : (2:K) ≠ 0) : False := by
  have z : 2*x=0 := by linear_combination h
  exact mul_ne_zero h2 hx z

theorem unit_case (u w l : K) (hu : u ≠ 0) (hw : w ≠ 0) (hl : 4*l^2-1 ≠ 0) :
    (4*l^2-1)*u^5*w ≠ 0 := mul_ne_zero (mul_ne_zero hl (pow_ne_zero _ hu)) hw

theorem corner (w : K) (hw : w ≠ 0) : w^2*((-w)^2) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hw) (pow_ne_zero 2 (neg_ne_zero.mpr hw))

#print axioms gaps
#print axioms propagate
#print axioms first_row
#print axioms edge
#print axioms sign
#print axioms unit_case
#print axioms corner
end Window50
