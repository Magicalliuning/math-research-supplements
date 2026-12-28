import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace ResidueDirections

variable {K : Type*} [Field K]

theorem derivativeRow (a b u s t p r w : K)
    (h : a*u+s+p*r=0) (k : b*u+t+p*w=0) :
    b*s-a*t = p*(a*w-b*r) := by
  linear_combination b*h-a*k

theorem fullDivisor (a b c d x y r s p : K)
    (h : a*x+b*y=p*r) (j : c*x+d*y=p*s) :
    (a*d-b*c)*x=p*(d*r-b*s) ∧ (a*d-b*c)*y=p*(a*s-c*r) := by
  constructor
  · linear_combination d*h-b*j
  · linear_combination a*j-c*h

theorem affineDifference (a b c d : K) (ha : a ≠ 0) (hc : c ≠ 0) :
    b/a=d/c ↔ a*d-b*c=0 := by
  rw [div_eq_div_iff ha hc,sub_eq_zero,mul_comm a d,eq_comm]

theorem logRule (u x u' x' p : K) (hx : x ≠ 0)
    (h : x'/x=p*(u'/u)) : x'=(p*(x/u))*u' := by
  rw [div_eq_iff hx] at h
  rw [h]
  ring

theorem nextOrder (a b p c : K) (u v : ℕ → K)
    (h : ∀ n : ℕ, ((n:K)+1)*u (n+1) + a*(n:K)*u n = b*u n)
    (n : ℕ) (hn : (n:K)+1 ≠ 0) (he : u n = c*v n)
    (hp : p=b-a*(n:K)) : u (n+1)=p/((n:K)+1)*c*v n := by
  rw [hp]
  field_simp
  linear_combination h n + (b-a*(n:K))*he

theorem shortRelation (B b L L₀ R : K)
    (h : B=b*L₀-b*L) (d : b ≠ 0) (hb : B=b*R) :
    R=L₀-L := by
  apply mul_left_cancel₀ d
  rw [← hb,h,mul_sub]

theorem isolate (a b c x y z : K) (hb : b ≠ 0)
    (hx : a*x=b*y) (hz : b*y=c*z)
    (h : x=0 ∨ z=0) : y=0 := by
  apply (mul_eq_zero.mp (show b*y=0 by
    rcases h with e|e
    · rw [← hx,e,mul_zero]
    · rw [hz,e,mul_zero])).resolve_left
  exact hb

theorem lowest (p m δ : ℝ) (hd : 0 < δ) (h : p ≤ 1-δ) :
    p-m < 1-m := by linarith

theorem highest (p m δ : ℝ) (hd : 0 < δ) (h : p ≤ m-δ) :
    p < m := by linarith

theorem exponentRatio (a b : ℝ) (r : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a < 1) (hy : b < 1) (h : a-b=(r:ℝ)) : a=b := by
  have h₁ : (-1:ℤ)<r := by exact_mod_cast (show (-1:ℝ)<(r:ℝ) by linarith)
  have h₂ : r<(1:ℤ) := by exact_mod_cast (show (r:ℝ)<1 by linarith)
  have : r=0 := by omega
  rw [this,Int.cast_zero] at h
  exact sub_eq_zero.mp h

end ResidueDirections
#print axioms ResidueDirections.derivativeRow
#print axioms ResidueDirections.fullDivisor
#print axioms ResidueDirections.affineDifference
#print axioms ResidueDirections.logRule
#print axioms ResidueDirections.nextOrder
#print axioms ResidueDirections.shortRelation
#print axioms ResidueDirections.isolate
#print axioms ResidueDirections.lowest
#print axioms ResidueDirections.highest
#print axioms ResidueDirections.exponentRatio
