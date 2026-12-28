import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic

namespace Unramified48

variable {K : Type} [Field K] (h5 : (5:K) = 0)

include h5 in
theorem two_ne : (2:K) ≠ 0 := by
  intro h
  have e : (1:K) = 0 := by linear_combination 3*h-h5
  exact one_ne_zero e

include h5 in
theorem first_coef (a b e g l : K) :
    3*a*(l+b*g-2*e^2)+2*b*(a*g+b*e)+e*(a*e+3*b^2) = 3*a*l := by
  linear_combination (a*b*g-a*e^2+b^2*e)*h5

include h5 in
theorem first_conflict (a l n : K) (ha : a ≠ 0) (hn : n ≠ 0)
    (y2 : 2*(3*a*l)*(2*a)=6*l*a^2) (y0 : (3*a*l)^2 = 6*n*a^2) : False := by
  have e : a^2*l=0 := by linear_combination y2 - a^2*l*h5
  have hl := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 ha)
  have u : n*a^2=0 := by
    linear_combination -y0 + 9*a^2*l*hl - n*a^2*h5
  exact mul_ne_zero hn (pow_ne_zero 2 ha) u

theorem last_col (b k : K) (hb : b ≠ 0) (hk : b*k^2=0) : k=0 := by
  by_contra H
  exact mul_ne_zero hb (pow_ne_zero 2 H) hk

include h5 in
theorem second_coef (b g e j l : K) :
    (4*j+3*e*(b*e)+g*(3*b^2))-2*(2*j+2*b*(l+b*g-2*e^2)+
      3*e*(b*e)+4*g*(3*b^2)) = b*l := by
  linear_combination (-b*l-5*b^2*g+b*e^2)*h5

include h5 in
theorem second_conflict (b l n u t : K) (hb : b ≠ 0) (hn : n ≠ 0)
    (y2 : 2*b*u=4*b^2*l) (y0 : u^2=4*n*b^2)
    (edge : t-2*u=b*l) (y3 : 2*b*u+b*t=3*l*b^2) : False := by
  have e : 2*b*(u-2*b*l)=0 := by linear_combination y2
  have eu := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (two_ne h5) hb)
  have et : t=0 := by linear_combination edge+2*eu+b*l*h5
  have eb : b^2*l=0 := by linear_combination y3-y2-b*et
  have el := (mul_eq_zero.mp eb).resolve_left (pow_ne_zero 2 hb)
  have ep : u=0 := by linear_combination eu + 2*b*el
  have en : (2:K)^2*n*b^2=0 := by linear_combination -y0+u*ep
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (two_ne h5)) hn) (pow_ne_zero 2 hb) en

theorem forbidden (m r : ℕ) (h : m ≤ 8) (hr : 1 ≤ r) : m - 4*r < 5 := by
  omega

#print axioms two_ne
#print axioms first_coef
#print axioms first_conflict
#print axioms last_col
#print axioms second_coef
#print axioms second_conflict
#print axioms forbidden
end Unramified48
