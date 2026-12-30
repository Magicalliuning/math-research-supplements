import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic

namespace Bridge45
variable {K : Type} [Field K] (a b c p q : K) (h5 : (5:K)=0)

theorem shear (t : K) :
    (b+t*a)^2 - a*(2*c+2*t*b+t^2*a) = b^2 - 2*a*c := by ring

theorem isotropic (u v w : K) (hh : v^2=2*u*w)
    (ho : b*v=a*w+c*u) :
    (b^2-2*a*c)*u^2=(b*u-a*v)^2 := by
  linear_combination 2*a*u*ho-a^2*hh

include h5 in
theorem nz2 : (2:K) ≠ 0 := by
  intro h
  have he : (1:K)=0 := by linear_combination 3*h-h5
  exact one_ne_zero he
include h5 in
theorem nz4 : (4:K) ≠ 0 := by
  intro h
  have he : (1:K)=0 := by linear_combination h5-h
  exact one_ne_zero he

include h5 in
theorem branchI (hx : 2*b=0) (hy : 4*a*c+3*b^2=0) :
    b=0 ∧ (a=0 ∨ c=0) := by
  have hb := (mul_eq_zero.mp hx).resolve_left (nz2 h5)
  have hh : 4*(a*c)=0 := by rw [hb] at hy; simpa [mul_assoc] using hy
  exact ⟨hb,mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (nz4 h5))⟩

include h5 in
theorem branchII (h1 : a+2*p^2=0) (h2 : 3*p*q=0)
    (h3 : 2*c+3*q^2=0) (h4 : 4*b=0) :
    a=3*p^2 ∧ (p=0 ∨ q=0) ∧ c=q^2 ∧ b=0 := by
  have hp : p*q=0 := by linear_combination 2*h2-p*q*h5
  refine ⟨?_,mul_eq_zero.mp hp,?_,(mul_eq_zero.mp h4).resolve_left (nz4 h5)⟩
  · linear_combination h1-p^2*h5
  · linear_combination 3*h3-(c+2*q^2)*h5

include h5 in
theorem pole_pair (h1 : p^4=0) (h2 : p+2*q=0) :
    p=0 ∧ q=0 := by
  have hp : p=0 := by by_contra hn; exact (pow_ne_zero 4 hn) h1
  rw [hp,zero_add] at h2
  exact ⟨hp,(mul_eq_zero.mp h2).resolve_left (nz2 h5)⟩

include h5 in
theorem two_orders (h1 : p=0) (h2 : 2*q+3*p^2=0) :
    p=0 ∧ q=0 := by
  have h : 2*q=0 := by simpa [h1] using h2
  exact ⟨h1,(mul_eq_zero.mp h).resolve_left (nz2 h5)⟩

theorem first_bound (x y k : ℤ) (hx : x≤4) (hy : y≤4)
    (h : 6*k < 3*x+2*y-6) : k≤2 := by omega

theorem second_bound (x y k : ℤ) (hx : x≤4) (hy : y≤4)
    (h : 4*k < 2*x+y-4) : k≤1 := by omega

#print axioms shear
#print axioms isotropic
#print axioms nz2
#print axioms nz4
#print axioms branchI
#print axioms branchII
#print axioms pole_pair
#print axioms two_orders
#print axioms first_bound
#print axioms second_bound
end Bridge45
