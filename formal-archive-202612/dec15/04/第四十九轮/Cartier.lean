import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
namespace Cartier49

variable {K : Type} [Field K] (h5 : (5:K)=0)

theorem second_identity (a b u v r s : K) :
    (a*b)*(r*b-2*u*v+a*s) =
    (a*b)*(r*b+2*u*v+a*s) - (u*b+a*v)^2 + (u*b-a*v)^2 := by ring

-- [x^4] of a'/a for a = 1 + u x + v x^2 + w x^3 + z x^4.
include h5 in
theorem log_four (u v w z : K) :
    u*(u^4-3*u^2*v+v^2+2*u*w-z)+2*v*(-u^3+2*u*v-w)+
    3*w*(u^2-v)-4*z*u = u^5 := by
  linear_combination (-u^3*v+u*v^2+u^2*w-u*z-v*w)*h5

theorem quotient_four (d2 d3 d4 n2 n3 n4 s p : K)
    (q2 : n2=d2) (q3 : n3+p*n2=d3) (q4 : n4+p*n3+s*n2=d4) :
    n4=d4-p*d3+(p^2-s)*d2 := by
  linear_combination q4-p*q3+(p^2-s)*q2

theorem signs (a b i : K) (hi : i^2= -1) :
    b-i*a= -i*(a+i*b) ∧ b+i*a=i*(a-i*b) := by
  constructor
  · linear_combination b*hi
  · linear_combination b*hi

include h5 in
theorem disjoint (i a : K) (hi : i ≠ 0) (ha : a ≠ 0) (hs : i*a= -i*a) : False := by
  have q : i*a=0 := by linear_combination 3*hs-i*a*h5
  exact mul_ne_zero hi ha q

include h5 in
theorem radial (a b c d f g : K) (h1 : b=2*d) (h2 : 2*c=f)
    (r1 : a=0) (r2 : b+d=0) (r3 : c+f=0) (r4 : g=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 := by
  have hd : d=0 := by linear_combination 2*r2-2*h1-d*h5
  have hc : c=0 := by linear_combination 2*r3+2*h2-c*h5
  exact ⟨r1,by linear_combination r2-hd,hc,hd,by linear_combination r3-hc,r4⟩

theorem order_gap (e b r : ℕ) (hb : b < e) (hr : 0 < r) (h : 3*r ≤ b) :
    5*r < 4*e ∧ 5*r < e+2*b ∧ 5*r < r+2*b ∧ 5*r < 2*b+3*r := by
  omega

theorem aligned (a b c x y : K) (h1 : y*a=x*b) (h2 : y*b=x*c) (hne : x≠0 ∨ y≠0) :
    a*c=b^2 := by
  rcases hne with hx | hy
  · have h : x*(a*c-b^2)=0 := by linear_combination b*h1-a*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)
  · have h : y*(a*c-b^2)=0 := by linear_combination c*h1-b*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)

#print axioms second_identity
#print axioms log_four
#print axioms quotient_four
#print axioms signs
#print axioms disjoint
#print axioms radial
#print axioms order_gap
#print axioms aligned
end Cartier49
