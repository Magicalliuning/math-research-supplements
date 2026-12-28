import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
namespace Null42
variable {K : Type} [Field K]

theorem vanish_jets (a b c d e : K) (h0 : a*a=0)
    (h2 : 2*a*c-b*b=0) (h4 : 2*a*e-2*b*d+c*c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have ha := (mul_eq_zero.mp h0).elim id id
  have hb : b*b=0 := by simpa [ha] using h2
  have hb' := (mul_eq_zero.mp hb).elim id id
  have hc : c*c=0 := by simpa [ha,hb'] using h4
  exact ⟨ha,hb',(mul_eq_zero.mp hc).elim id id⟩

theorem split (x y : K) (h4 : (4:K) ≠ 0)
    (hp : x+2*y=0) (hm : x-2*y=0) : y=0 := by
  have hy : 4*y=0 := by linear_combination hp-hm
  exact (mul_eq_zero.mp hy).resolve_left h4

theorem quintic (a b c d : K)
    (h : a*c=b^2) (h' : a*d=b*c) : a^2*d=b^3 := by
  linear_combination a*h'+b*h

theorem quintic_axis (b c d : K)
    (h : (0:K)*c=b^2) (h' : b*d=c^2) : b=0 ∧ c=0 := by
  have hb : b=0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) (h.symm.trans (zero_mul _))
  refine ⟨hb,?_⟩
  rw [hb] at h'
  by_contra hn
  exact (pow_ne_zero 2 hn) (h'.symm.trans (zero_mul _))

theorem mixed (a b c d : K) (h5 : (5:K)=0) :
    4*a*(4*d)+3*b*(3*c)+2*c*(2*b)+d*a=2*(a*d-b*c) := by
  linear_combination (3*a*d+3*b*c)*h5

theorem quadratic (a b c : K) (h5 : (5:K)=0) :
    b^4+12*a*c*b^2+6*a^2*c^2=(b^2+a*c)^2 := by
  linear_combination (2*a*c*b^2+a^2*c^2)*h5

theorem quartic (b e : K) (h5 : (5:K)=0)
    (he : b^2+2*e=0) (h : e^2+6*b^2*e+(b^2+2*e)^2=0) :
    b=0 ∧ e=0 := by
  have h1 : e=2*b^2 := by linear_combination 3*he-(b^2+e)*h5
  have h2 : b^4=0 := by
    rw [h1] at h
    linear_combination h-8*b^4*h5
  have hb : b=0 := by by_contra hn; exact (pow_ne_zero 4 hn) h2
  exact ⟨hb, by simp [h1,hb]⟩

#print axioms vanish_jets
#print axioms split
#print axioms quintic
#print axioms quintic_axis
#print axioms mixed
#print axioms quadratic
#print axioms quartic
end Null42
