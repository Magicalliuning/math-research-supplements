import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
namespace Modular47

variable {K : Type} [Field K] (a b c w g h u n : K) (h5 : (5:K)=0)

include h5 in
theorem nz3 : (3:K) ≠ 0 := by
  intro H
  have H' : (1:K)=0 := by linear_combination 2*H-h5
  exact one_ne_zero H'

theorem odd_last (h1 : c ≠ 0) (q : c^2=0) : False :=
  (pow_ne_zero 2 h1) q

include h5 in
theorem quintic (hc : c ≠ 0)
    (p : 4*w+4*a*c=0) (q : 4*w+3*a*c=0)
    (r : 3*b*c=0) : a=0 ∧ b=0 := by
  have ha : a*c=0 := by linear_combination p-q
  have hb : 3*(b*c)=0 := by simpa [mul_assoc] using r
  exact ⟨(mul_eq_zero.mp ha).resolve_right hc,
    (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (nz3 h5))).resolve_right hc⟩

include h5 in
theorem quad_shift (p p1 p2 r2 : K) (he : 2*r2+2*p1^2+2*p*p2=0) :
    r2+p*p2-p1^2= -2*p1^2 := by
  have h2 : 2*(r2+p*p2+p1^2)=0 := by linear_combination he
  have h2' : 2 ≠ (0:K) := by
    intro ht
    have H : (1:K)=0 := by linear_combination 3*ht-h5
    exact one_ne_zero H
  have hz := (mul_eq_zero.mp h2).resolve_left h2'
  linear_combination hz

include h5 in
theorem pure_conflict (hn : n ≠ 0) (hg : g ≠ 0)
    (top : -2*c*h=1) (mixed : u=n*h*g) (next : -c*u=2*n*g) : False := by
  have he : 3*(n*g)=0 := by
    linear_combination -2*next-2*c*mixed+n*g*top
  exact (mul_ne_zero (nz3 h5) (mul_ne_zero hn hg)) he

theorem overlap (v : K) (hv : v ≠ 0) (h0 : 2*v=0)
    (h2 : (2:K) ≠ 0) : False := (mul_ne_zero h2 hv) h0

#print axioms nz3
#print axioms odd_last
#print axioms quintic
#print axioms quad_shift
#print axioms pure_conflict
#print axioms overlap
end Modular47
