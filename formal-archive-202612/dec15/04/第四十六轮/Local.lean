import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Basic

namespace Local46
variable {K : Type} [Field K] (a b c d p q l : K) (h5 : (5:K)=0)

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
theorem cubic (h1 : b^2+2*a*c=0) (h2 : a*d+b*c=0)
    (h3 : c^2+2*b*d ≠ 0) : a=0 ∧ b=0 := by
  have hh : a*(c^2+2*b*d)=0 := by
    have ht : 2*(a*(c^2+2*b*d))=0 := by
      linear_combination c*h1+4*b*h2-b^2*c*h5
    exact (mul_eq_zero.mp ht).resolve_left (nz2 h5)
  have ha := (mul_eq_zero.mp hh).resolve_right h3
  refine ⟨ha,?_⟩
  have hb : b^2=0 := by simpa [ha] using h1
  by_contra hn
  exact (pow_ne_zero 2 hn) hb

include h5 in
theorem no_pole (h : 4*p^2=0) : p=0 := by
  have hp := (mul_eq_zero.mp h).resolve_left (nz4 h5)
  by_contra hn
  exact (pow_ne_zero 2 hn) hp

include h5 in
theorem mixed_poles (h1 : 3*p+4*q=0) (h2 : 4*p+4*q=0) :
    p=0 ∧ q=0 := by
  have hp : p=0 := by linear_combination h2-h1
  have hq : 4*q=0 := by simpa [hp] using h2
  exact ⟨hp,(mul_eq_zero.mp hq).resolve_left (nz4 h5)⟩

include h5 in
theorem second_contact (h1 : p^4=0) (h2 : 4*p^2+3*p*q+4*q^2=0) :
    p=0 ∧ q=0 := by
  have hp : p=0 := by by_contra hn; exact (pow_ne_zero 4 hn) h1
  exact ⟨hp,no_pole q h5 (by simpa [hp] using h2)⟩

include h5 in
theorem last_contact (h1 : 4*l+4*p+q^2=0)
    (h2 : (l+p)^2+3*(l+p)*q^2+2*q^4=0) : 2*l+2*p+4*q^2=0 := by
  have h : l+p=q^2 := by linear_combination (l+p)*h5-h1
  have hq : q^4=0 := by
    rw [h] at h2
    linear_combination h2-q^4*h5
  have hq' : q=0 := by by_contra hn; exact (pow_ne_zero 4 hn) hq
  rw [hq'] at h ⊢
  linear_combination 2*h

theorem odd_poles (d k : ℤ) (hd : d≤8) (hk : 1≤k)
    (h1 : 2*k<d-1) (h2 : d-1≤3*k) :
    (d=4 ∧ k=1) ∨ (d=6 ∧ k=2) ∨ (d=7 ∧ k=2) ∨ (d=8 ∧ k=3) := by omega

theorem even_poles (d k : ℤ) (hd : d≤8) (hk : 1≤k)
    (h1 : 2*k<d) (h2 : d≤3*k) :
    (d=3 ∧ k=1) ∨ (d=5 ∧ k=2) ∨ (d=6 ∧ k=2) ∨
    (d=7 ∧ k=3) ∨ (d=8 ∧ k=3) := by omega

#print axioms nz2
#print axioms nz4
#print axioms cubic
#print axioms no_pole
#print axioms mixed_poles
#print axioms second_contact
#print axioms last_contact
#print axioms odd_poles
#print axioms even_poles
end Local46
