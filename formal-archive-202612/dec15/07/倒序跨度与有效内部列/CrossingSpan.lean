import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace CrossingSpan

variable {K : Type*} [Field K]

theorem twoStep (m l n f r s : ℝ) :
    1-(m-f-r*(n-f))*s+(l-f-r*(n-f))*s=1-(m-l)*s := by ring

theorem lastUnit (m l n f r s : ℝ) :
    1+(l-f-r*(n-f))*s=2-(1-(m-f-r*(n-f))*s)-(m-l)*s := by ring

theorem movingCut (m n f a r s : ℝ) :
    1-(m-a-r*(n-a))*s=1-(m-f-r*(n-f))*s+(1-r)*(a-f)*s := by ring

theorem cross (a t w b : ℝ) (hb : b ≤ 1) (hw : w ≤ 0)
    (h : a<0 → w ≤ a-t) (j : t<0 → 2-w-b ≤ t-a) :
    0 ≤ t ∧ w ≤ a ∧ 0 < 2-w-b+a := by
  have ht : 0 ≤ t := by
    by_contra! hn
    have hj := j hn
    have ha := h (by linarith)
    linarith
  have ha : w ≤ a := by
    by_cases v : a<0
    · linarith [h v]
    · linarith
  exact ⟨ht,ha,by linarith⟩

theorem strictShift (x y s : ℝ) (hs : 0 < s)
    (h : 1 < x*s) (g : (x-y)*s ≤ 1) : 0 < y := by
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hs.le]

theorem selfTerm (A X : K) (d k : ℕ) (h : 1+A ≠ 0)
    (g : X^(d+k)+A*X^d*X^k=0) : X=0 := by
  have hr : (1+A)*X^(d+k)=0 := by
    rw [add_mul, one_mul, pow_add, ← mul_assoc A]
    rw [pow_add] at g
    exact g
  exact Classical.byContradiction (fun hx => (pow_ne_zero (d+k) hx) ((mul_eq_zero.mp hr).resolve_left h))

theorem projected (v R T l D z x y P B : K)
    (h : v+l*y-R*x+P*z=0)
    (g : T+D*y+B*z=0) :
    R*B*x+(D*P-B*l)*y+(T*P-B*v)=0 := by
  linear_combination P*g-B*h

theorem invariant (u v w s t : K) :
    s*(t*u-v)-(t*(s*u)-w) = w-s*v := by ring

theorem extract (x y s N m h : K)
    (a : x=s*N) (b : y = -s) (g : x+m*y+h=0) :
    h=s*(m-N) := by linear_combination g-a-m*b

theorem uniqueLine (a b m n r t x y : K) (g : a ≠ b)
    (h₁ : r=a*(m-x)) (h₂ : r=b*(m-y))
    (h₃ : t=a*(n-x)) (h₄ : t=b*(n-y)) : m=n ∧ r=t := by
  have ha : (a-b)*(m-n)=0 := by linear_combination -h₁+h₂+h₃-h₄
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr g))
  rw [he] at h₁
  exact ⟨he,h₁.trans h₃.symm⟩

theorem affineRatio (s N m h : K) (hs : s ≠ 0)
    (g : h=s*(m-N)) : N+h*(1/s)=m := by
  rw [g]
  field_simp
  ring

theorem returnPath (a j l t : K) :
    (j-t*l)-a*(1-t) = (j-a)-t*(l-a) := by ring

end CrossingSpan
#print axioms CrossingSpan.twoStep
#print axioms CrossingSpan.lastUnit
#print axioms CrossingSpan.movingCut
#print axioms CrossingSpan.cross
#print axioms CrossingSpan.strictShift
#print axioms CrossingSpan.selfTerm
#print axioms CrossingSpan.projected
#print axioms CrossingSpan.invariant
#print axioms CrossingSpan.extract
#print axioms CrossingSpan.uniqueLine
#print axioms CrossingSpan.affineRatio
#print axioms CrossingSpan.returnPath
