import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic

namespace Slope44
variable {K : Type} [Field K] (a p q r : K) (h5 : (5:K)=0)
include h5 in
theorem nz2 : (2:K) ≠ 0 := by
  intro h
  have he : (1:K)=0 := by linear_combination 3*h-h5
  exact one_ne_zero he
include h5 in
theorem nz3 : (3:K) ≠ 0 := by
  intro h
  have he : (1:K)=0 := by linear_combination 2*h-h5
  exact one_ne_zero he
include h5 in
theorem nz4 : (4:K) ≠ 0 := by
  intro h
  have he : (1:K)=0 := by linear_combination h5-h
  exact one_ne_zero he
include h5 in
theorem weight8 (ha : a ≠ 0) (h : r-a*q=0) (hx : 2*q-4*a*p=0)
    (hy : 2*q+2*a*p=0) : p=0 ∧ q=0 ∧ r=0 := by
  have hp : a*p=0 := by linear_combination hy-hx-a*p*h5
  have hq : 2*q=0 := by linear_combination hx+4*hp
  have hq' := (mul_eq_zero.mp hq).resolve_left (nz2 h5)
  exact ⟨(mul_eq_zero.mp hp).resolve_left ha,hq',by simpa [hq'] using h⟩

include h5 in
theorem weight9 (h : q-a*p=0) (hx : 3*p=0) : p=0 ∧ q=0 := by
  have hp := (mul_eq_zero.mp hx).resolve_left (nz3 h5)
  exact ⟨hp,by simpa [hp] using h⟩

include h5 in
theorem weight10 (ha : a ≠ 0) (hx : 2*q-4*a*p=0) (hy : 4*q=0) :
    p=0 ∧ q=0 := by
  have hq := (mul_eq_zero.mp hy).resolve_left (nz4 h5)
  have hp : 4*a*p=0 := by linear_combination 2*hq-hx
  exact ⟨(mul_eq_zero.mp hp).resolve_left (mul_ne_zero (nz4 h5) ha),hq⟩
include h5 in
theorem weight11 (h : 3*p=0) : p=0 :=
  (mul_eq_zero.mp h).resolve_left (nz3 h5)

theorem weight12 (h : -p^2=0) : p=0 := by
  by_contra hn
  exact (neg_ne_zero.mpr (pow_ne_zero 2 hn)) h

theorem pole (x y k : ℤ) (hx : x ≤ 4) (hy : y ≤ 4)
    (hk : 1 ≤ k) (h : 2+6*k ≤ 2*x+y) :
    k=1 ∧ 8 ≤ 2*x+y ∧ 2*x+y ≤ 12 := by omega

theorem tie (r s b : ℤ) (hr : 2*s < 3*r) (hb : 0 ≤ b) :
    3*r+b ≠ 2*s := by omega

#print axioms nz2
#print axioms nz3
#print axioms nz4
#print axioms weight8
#print axioms weight9
#print axioms weight10
#print axioms weight11
#print axioms weight12
#print axioms pole
#print axioms tie
end Slope44
