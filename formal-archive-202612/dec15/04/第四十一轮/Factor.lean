import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace Factor41
variable {R : Type} [CommRing R]

theorem gauge (L U J : R) (h : L*J=0) :
    L*(U*(1+J))=L*U := by linear_combination U*h

theorem pair_change (H M J K : R) (h : J*K=0) (hj : M*J=0) (hk : M*K=0) :
    H*(1+M)*(1+J)*(1+K)=H*(1+(M+J+K)) := by
  linear_combination H*(1+M)*h+H*hj+H*hk

theorem first (y p a b l : R) :
    (a-l*b)*(-y-l*p)-(y-l*p)*(-a-l*b)=2*l*(y*b-p*a) := by ring

theorem second (y p a b c d l : R) :
    (c-l*d)*(-y-l*p)+(y-l*p)*(-c-l*d)-2*(a-l*b)*(-a-l*b)=
      2*(a^2-y*c+l^2*(p*d-b^2)) := by ring

theorem combine (l m a b c d u v x y p q : R) :
    (c*u+2*a*x+l*p)*(m*v)+(l*u)*(d*v+2*b*y+m*q)-
      2*(a*u+l*x)*(b*v+m*y) =
    (c*m+l*d-2*a*b)*(u*v)+2*(a*m-l*b)*(x*v-u*y)+
      (l*m)*(p*v+u*q-2*x*y) := by ring

theorem unit_log (u v a b x y : R) :
    (u*v)*(x*v+u*y-2*a*b) =
      (u*v)*(x*v+u*y+2*a*b)-(a*v+u*b)^2+(a*v-u*b)^2 := by ring

theorem remove_scalar (g q d a f : R) (h : f^2=1) :
    q+2*d*a*g+d*a^2*f - d*f*(g+a*f)^2 = q-d*f*g^2 := by
  linear_combination (-2*d*a*g-d*a^2*f)*h

theorem cross_cancel (x r : R) (h : x^5=0) :
    (x-2*r*x^3)*(2*x+4*r*x^3) = 2*x^2 := by
  linear_combination -8*r^2*x*h

theorem contradiction_of_identity {K : Type} [Field K] (S Q : Fin 39 → K)
    (h : ∑ i, S i*Q i = 1) (hz : ∀ i, Q i=0) : False := by
  simp [hz] at h

#print axioms gauge
#print axioms pair_change
#print axioms first
#print axioms second
#print axioms combine
#print axioms unit_log
#print axioms remove_scalar
#print axioms cross_cancel
#print axioms contradiction_of_identity
end Factor41
