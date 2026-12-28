import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace AlternatingMarks

theorem valuationSplit (r t b : ℝ)
    (l : b < 1 → r=t-(2-b)) (u : 1<b → r=t-1)
    (he : t ≤ r) : b=1 := by
  rcases lt_trichotomy b 1 with a|a|a
  · linarith [l a]
  · exact a
  · linarith [u a]

theorem scaleTerm (k d w b : ℝ) :
    d*(2-b-w)-k*w = d*(2-b)-(k+d)*w := by ring

theorem boundary (m l n f s : ℝ) (h : (m-l)*s=1)
    (j : 2*(1-(m-f-(n-f)/2)*s) = 1) :
    m+l=n+f := by
  have hn : s ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact one_ne_zero h.symm
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (m+l-(n+f))*s=0 by linear_combination -h-j)).resolve_right hn

theorem lengths (m l n f : ℝ) (h : m+l=n+f) :
    2*(m-f-(n-f)/2)=m-l := by linear_combination h

theorem separated (h : ℝ) (a : 4 ≤ h) :
    h^2+2 < (h+1)^2 ∧ 49*(h^2+2) < 64*(h+1)^2 := by
  constructor <;> nlinarith

theorem cubic (h : ℝ) :
    h*(h-1)*(h-2)-3*(h-1)=(h-1)*(h-3)*(h+1) ∧
    h*(h-1)*(h-2)-6=(h-3)*(h^2+2) := by
  constructor <;> ring

variable {K : Type*} [Field K]

theorem splitRoot (A X Y B Z : K) (k d : ℕ) (ha : A ≠ 0) (e : Y=A*Z) :
    Z^(k+d)+B*X^d*Z^k=Y^(k+d)/A^(k+d)+B*X^d*(Y^k/A^k) := by
  rw [e,mul_pow,mul_pow A Z]
  field_simp

theorem project (x y z m n a b p q r t : K)
    (h : x+m*y+n*z=a) (g : y+p*z=b)
    (k : q=x+r*y+t*z) :
    q=a+(r-m)*(b-p*z)+(t-n)*z := by
  linear_combination k+h+(r-m)*g

theorem squareTest (a b c t : K)
    (hc : c ≠ 0) (h : (c*b)^2=4*a*(c*t)) :
    c*b^2=4*a*t := by
  have e : c*(c*b^2-4*a*t)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc)

theorem twoOtherRows (a b c d r : K) (hb : b ≠ 0)
    (h : (c-r)*b^2=a) (g : (d-r)*b^2=a) :
    c=d := by
  have z : (c-d)*b^2=0 := by linear_combination h-g
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ hb))

theorem threePoint (a b r s t x y z : K) (u : x=a+b*r) (v : y=a+b*s)
    (w : z=a+b*t) : (s-t)*x+(t-r)*y+(r-s)*z=0 := by
  rw [u,v,w]
  ring

theorem splitFactor (M r t : K) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    M*r^(c-b)*r^(b-a)*t = M*r^(c-a)*t := by
  rw [mul_assoc M, ← pow_add,show c-b+(b-a)=c-a by omega]

end AlternatingMarks
#print axioms AlternatingMarks.valuationSplit
#print axioms AlternatingMarks.scaleTerm
#print axioms AlternatingMarks.boundary
#print axioms AlternatingMarks.lengths
#print axioms AlternatingMarks.separated
#print axioms AlternatingMarks.cubic
#print axioms AlternatingMarks.splitRoot
#print axioms AlternatingMarks.project
#print axioms AlternatingMarks.squareTest
#print axioms AlternatingMarks.twoOtherRows
#print axioms AlternatingMarks.threePoint
#print axioms AlternatingMarks.splitFactor
