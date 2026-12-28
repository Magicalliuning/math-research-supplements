import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
namespace Top40

theorem truncation {R : Type} [CommRing R] (x b c : R)
    (h : x^2+b*x+c=0) (b2 : b^2=0) (bc : b*c=0) (c2 : c^2=0) : x^4=0 := by
  have h1 : x^2= -(b*x+c) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h)
  rw [show x^4 = (x^2)^2 by ring, h1]
  linear_combination x^2*b2+2*x*bc+c2

theorem cubic {K : Type} [Field K] (a b c d : K)
    (h1 : b^2+2*a*c=0) (h2 : a*d+b*c=0) :
    2*a*c= -b^2 ∧ 2*a^2*d=b^3 := by
  constructor
  · linear_combination h1
  · linear_combination 2*a*h2 - b*h1

theorem cubic_zero {K : Type} [Field K] (b c d : K)
    (h : b^2=0) (h' : c^2+2*b*d=0) : b=0 ∧ c=0 := by
  have hb : b=0 := by by_contra hn; exact (pow_ne_zero 2 hn) h
  rw [hb, mul_zero, zero_mul, add_zero] at h'
  exact ⟨hb, by by_contra hn; exact (pow_ne_zero 2 hn) h'⟩

theorem pairs {K : Type} [Field K] (a b : K)
    (h5 : (5:K)=0) (hne : a^2+b^2 ≠ 0)
    (h1 : a^2+b^2 = 4*a^2+2*a*b)
    (h2 : a^2+b^2 = a*b+a^2+4*b^2) : False := by
  have hx : b*(a+3*b)=0 := by linear_combination -h2
  apply hne
  rcases mul_eq_zero.mp hx with hb|hab
  · rw [hb] at h1 ⊢
    linear_combination 3*h1+2*a^2*h5
  · linear_combination (a-3*b)*hab+2*b^2*h5

theorem third_pair {K : Type} [Field K] (A B C : K) (h5 : (5:K)=0) :
    (3*A*B)*(2*B*C)+(2*A*C+3*B^2)*(3*A*C+3*B^2)=
    A*C*B^2+(A*C)^2+4*(B^2)^2 := by
  linear_combination ((A*C)^2+4*A*C*B^2+B^4)*h5

theorem centered {K : Type} [Field K] (g h : K)
    (h2 : (2:K)≠0) (h0 : 2*(h-g^2)=0) : h=g^2 :=
  sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)

#print axioms truncation
#print axioms cubic
#print axioms cubic_zero
#print axioms pairs
#print axioms third_pair
#print axioms centered
end Top40

namespace Top40
theorem two_not_enough :
    (1^2+4^2 : ZMod 5) = 2 ∧
    (4*1^2+2*1*4 : ZMod 5) = 2 ∧
    (1*4+1^2+4*4^2 : ZMod 5) = 4 ∧ (4 : ZMod 5) ≠ 2 := by decide
#print axioms two_not_enough
end Top40

namespace Top40
variable {K : Type} [Field K]

theorem row_vary (h2 : (2:K)≠0) (A q : K) (hA : A≠0) (hq : q≠0)
    (h : A*q=3*A*q) : False := by
  have hx : 2*(A*q)=0 := by linear_combination -h
  exact (mul_ne_zero h2 (mul_ne_zero hA hq)) hx

theorem moment_cancel (d L k v w : K) (hk : k≠0)
    (h : k^2=w*L^2) (h' : 2*v*k=w*L*d) : 2*L*v=d*k := by
  apply mul_right_cancel₀ hk
  linear_combination L*h' - d*h

theorem moment_force (h5 : (5:K)=0)
    (L d U : K) (hd : d≠0)
    (h : 32*U*d-4*L*d^3=L*d^3+6*U*d) : U=0 := by
  have hx : U*d=0 := by linear_combination h+(L*d^3-5*U*d)*h5
  exact (mul_eq_zero.mp hx).resolve_right hd

theorem last (h3 : (3:K)≠0) (x : K)
    (h : -x= -1) (h' : -(4*x)= -1) : False := by
  apply h3
  linear_combination 4*h - h'
#print axioms row_vary
#print axioms moment_cancel
#print axioms moment_force
#print axioms last
end Top40
