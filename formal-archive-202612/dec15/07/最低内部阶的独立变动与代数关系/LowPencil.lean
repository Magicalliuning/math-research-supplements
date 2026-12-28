import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace LowPencil

variable {K : Type*} [Field K]

theorem lowTranslation (T P M c r d s y z : K)
    (h : M + P*y + r*d*(z-y)=0) (e : T+c=0) (hp : c=P) (hs : s=M-T*z) :
    s + (P-r*d)*(y-z)=0 := by
  rw [hs]
  linear_combination h - z*e + z*hp

theorem eliminate (a b s t c d x : K)
    (h : t+(a-c)*x=0) (k : s+(b-c*d)*x=0) :
    a*s-b*t-c*(s-d*t)=0 := by
  linear_combination (a-c)*k - (b-c*d)*h

theorem leadingRows (x y p d v : K) (h : x = p*v) (j : y=p*d*v) :
    y-d*x=0 := by linear_combination j-d*h

theorem baseline {ι : Type*} (u : ι → K) (i j : ι)
    (hi : u i=0) (h : ∀ a, u a-u j=0) : ∀ a, u a=0 := by
  intro a
  linear_combination h a - h i + hi

theorem shiftRatio (G H A J : K) (h₁ : G-H ≠ 0) (h₂ : J-A ≠ 0)
    (h₃ : G-A ≠ 0) (h₄ : H-J ≠ 0) :
    let M := (G-J)*(H-A)/((J-A)*(G-H))
    M ≠ 1 ∧ (G-J)*(H-A)/((G-A)*(H-J))=M/(M-1) := by
  intro M
  have hM : M-1=(G-A)*(H-J)/((J-A)*(G-H)) := by
    unfold M
    field_simp
    ring
  constructor
  · apply sub_ne_zero.mp
    rw [hM]
    exact div_ne_zero (mul_ne_zero h₃ h₄) (mul_ne_zero h₂ h₁)
  · rw [hM]
    unfold M
    field_simp

theorem distinctRatios (x y : K) (hx : x-1 ≠ 0) (hy : y-1 ≠ 0)
    (h : x ≠ y) : x/(x-1) ≠ y/(y-1) := by
  intro e
  apply h
  have he := (div_eq_div_iff hx hy).1 e
  linear_combination -he

theorem scaleEntry (a j p : K) (ha : a ≠ 0) (hj : j ≠ 0) (h : a-p ≠ 0) :
    a/j*((j-p)/(a-p))=1-(a-j)/(a*j)*(p/(1-p/a)) := by
  have e : 1-p/a=(a-p)/a := by field_simp
  rw [e]
  field_simp
  ring

theorem rankSplit (a j p c d : K) (he : (p-a)*c=d) (h : a-p ≠ 0) :
    (p-j)*c=d*((j-p)/(a-p)) := by
  rw [← he]
  field_simp
  ring

theorem boundLast (x y a : ℝ) (h : |x| ≤ a)
    (k : a+1 < |y|) : x+y ≠ 1 := by
  intro e
  have he : y=1-x := by linarith
  rw [he] at k
  exact (not_lt_of_ge (by
    rw [abs_le] at h ⊢
    constructor <;> linarith : |1-x| ≤ a+1)) k

theorem update {ι : Type*} [Fintype ι] (a b : ι → K)
    (h : ∑ i, b i ≠ 1)
    (ha : ∀ i, a i=b i*(∑ j, a j)) : ∀ i, a i=0 := by
  have hz : ∑ i, a i=0 := by
    have hs : (∑ i, a i) = (∑ i, b i)*(∑ i, a i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => ha i)
    have hp : (∑ i, b i - 1)*(∑ i, a i)=0 := by linear_combination -hs
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h)
  intro i
  rw [ha i, hz, mul_zero]

end LowPencil
#print axioms LowPencil.lowTranslation
#print axioms LowPencil.eliminate
#print axioms LowPencil.leadingRows
#print axioms LowPencil.baseline
#print axioms LowPencil.shiftRatio
#print axioms LowPencil.distinctRatios
#print axioms LowPencil.scaleEntry
#print axioms LowPencil.rankSplit
#print axioms LowPencil.boundLast
#print axioms LowPencil.update
