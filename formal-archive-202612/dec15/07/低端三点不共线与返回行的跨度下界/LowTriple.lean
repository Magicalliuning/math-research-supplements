import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace LowTriple

theorem affine (r x y a b : ℝ) (h : a ≠ 0) (hb : b = r*a)
    (g : a*(y-1)=b*(x-1)) :
    y=(1-r)+r*x := by
  have hz : a*(y-((1-r)+r*x))=0 := by
    rw [hb] at g
    linear_combination g
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h)

theorem phase (r t c : ℝ) :
    (1-r)^2+r^2*t^2+2*r*(1-r)*t*c =
      (1+r*(t-1))^2-2*r*(1-r)*t*(1-c) := by ring

theorem nontrivial (r t e : ℝ) (hr : 0 < r) (hu : 6*r ≤ 5)
    (ht : 1 < t) (ht' : t ≤ 2) (hp : 12*(t-1)<e) :
    (1+r*(t-1))^2-2*r*(1-r)*t*e < 1 := by
  have he : 0 < e := by linarith
  have hb : 3*(t-1) < 2*(1-r)*t*e := by
    have h : 1 ≤ 6*(1-r)*t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h he.le]
  have h₁ : r*(t-1) ≤ 1 := by nlinarith
  have h₂ : 0 < r*(t-1) := mul_pos hr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h₁ h₂.le, mul_lt_mul_of_pos_left hb hr]

theorem positivePhase (r x y : ℝ) (h : y-1<r*(x-1)) :
    y < (1-r)+r*x := by linarith

theorem logarithm (a c x y z h : ℝ) (hc : c ≠ 0) :
    x-y+a/c*(z-y-h)=a/c*((z-x)-(a+c)/a*(y-x)-h) ∨ a=0 := by
  by_cases ha : a=0
  · exact Or.inr ha
  · left
    field_simp
    ring

theorem ratioCost (V W h : ℝ) (hh : 0 < h)
    (hw : W ≤ V*(1-1/h)) : V ≤ (V-W)*h := by
  have ht := mul_le_mul_of_nonneg_right hw hh.le
  have he : V*(1-1/h)*h=V*(h-1) := by field_simp
  linarith

theorem budget (a h : ℝ) (e : ℕ) :
    h^(e+1)*a^e = h*(h*a)^e := by rw [mul_pow,pow_succ]; ring

theorem determinant (a b c x y : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hg : 6*b ≤ 5*a) (hx : 12*x < c) (hy : 12*y < c) :
    b*x+a*y < (a-b)*c := by
  nlinarith [mul_lt_mul_of_pos_left hx hb, mul_lt_mul_of_pos_left hy ha,
    mul_le_mul_of_nonneg_right hg hc.le]

variable {K : Type*} [Field K]

theorem computeMu (G H A J P : K) (hp : P ≠ 0) (h : J-A ≠ 0)
    (hg : G-H ≠ 0) :
    ((G-A)*P/((J-A)*P)-1)*((H-A)/(G-H)) =
      (G-J)/(J-A)*((H-A)/(G-H)) := by
  field_simp
  ring

theorem commonPhase (x : K) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    x^(c-b)*x^(b-a)=x^(c-a) := by
  rw [← pow_add,show c-b+(b-a)=c-a by omega]

theorem split (k g h Z : K) (a : ℕ) (hg : g ≠ 0) (hh : h ≠ 0)
    (e : k/Z^a=g/h) (hz : Z ≠ 0) :
    Z^a=k*h/g := by
  have he := (div_eq_div_iff (pow_ne_zero a hz) hh).1 e
  apply (eq_div_iff hg).2
  rw [he,mul_comm]

end LowTriple
#print axioms LowTriple.affine
#print axioms LowTriple.phase
#print axioms LowTriple.nontrivial
#print axioms LowTriple.positivePhase
#print axioms LowTriple.logarithm
#print axioms LowTriple.ratioCost
#print axioms LowTriple.budget
#print axioms LowTriple.determinant
#print axioms LowTriple.computeMu
#print axioms LowTriple.commonPhase
#print axioms LowTriple.split
