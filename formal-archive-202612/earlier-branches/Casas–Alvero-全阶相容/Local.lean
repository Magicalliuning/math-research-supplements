import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace CACluster

variable {K : Type*} [Field K]

-- Linear reconstruction from all rounded rows, with an arbitrary evaluation functional.
theorem dualEvaluation {I : Type*} [Fintype I] [DecidableEq I]
    (row dual : I → I → K) (coeff eval : I → K)
    (h : ∀ i k, ∑ t, dual i t * row t k = if k = i then 1 else 0) :
    ∑ i, eval i * coeff i =
      ∑ t, (∑ i, eval i * dual i t) * (∑ k, row t k * coeff k) := by
  have hrec (i : I) : ∑ t, dual i t * (∑ k, row t k * coeff k) = coeff i := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h]
    simp
  calc
    _ = ∑ i, eval i * (∑ t, dual i t * (∑ k, row t k * coeff k)) := by
      simp only [hrec]
    _ = _ := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)

-- A strict maximum of a nonarchimedean size cannot vanish in a sum.
theorem strictTerm {I : Type*} (s : Finset I) (f : I → K) (a : K)
    (u : K → ℚ) (neg : ∀ x, u (-x) = u x)
    (sub : ∀ x y, u (x+y) ≤ max (u x) (u y)) (ha : u 0 < u a)
    (h : ∀ i ∈ s, u (f i) < u a) : a + ∑ i ∈ s, f i ≠ 0 := by
  classical
  have b : u (∑ i ∈ s, f i) < u a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using ha
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      apply lt_of_le_of_lt (sub _ _)
      exact max_lt (h i (Finset.mem_insert_self _ _))
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))
  intro hz
  have ht : ∑ i ∈ s, f i = -a := by linear_combination hz
  rw [ht, neg] at b
  exact (lt_irrefl _) b

theorem orderedErrors (x : ℚ) (hx : 0 < x) (h : 3*x < 1/2) :
    x < 2*x ∧ 2*x < 3*x ∧ 3*x < 1/2 ∧ 1/2 < (1:ℚ) := by
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨h, by linarith⟩

theorem firstRadius (t : ℚ) (h : 0 < t) (k : t < 2/7) :
    9*t < 2+2*t ∧ 9*t < 1+6*t ∧ 9*t < 3 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

theorem aboveSecond (t : ℚ) (h : 2/7 < t) :
    2+2*t < 1+6/7+3*t ∧ 2+2*t < 1+6*t ∧ 2+2*t < 9*t := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

theorem centralWeights (t : ℚ) (h : t < 3/5) :
    2+2*t < 3+t/3 ∧ 2+2*t < 4 := by
  exact ⟨by linarith, by linarith⟩

theorem satelliteWeights (t : ℚ) (h : 2/7 < t) (k : t < 15/14) :
    2+2/7+t < 2+2*t ∧ 2+2/7+t < 3+t/3 ∧ 2+2/7+t < 4 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

theorem gap (t : ℚ) (h : 1/3 ≤ t) (k : t = 2/7 ∨ 3/5 ≤ t) : 1 < 3*t := by
  rcases k with e|e <;> linarith

theorem endpoint (d E X : K) (h : d+E=0) (u : E = -2*X) : d = 2*X := by
  linear_combination h-u

theorem noCompletion (t : ℚ) (d E X : K) (h : d+E=0) (u : E = -2*X)
    (ht : 1/3 ≤ t) (hg : t = 2/7 ∨ 3/5 ≤ t) (hz : 1 < 3*t → X=0) (hd : d ≠ 0) :
    False := by
  apply hd
  rw [endpoint d E X h u, hz (gap t ht hg), mul_zero]

theorem edgeCase (d X : K) (e : d=2*X) (h : -2*X^2+X^2+X^3=0) :
    d = 0 ∨ d = 2 := by
  have a : X^2*(X-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp a with b | b
  · left
    rw [sq] at b
    rw [e, (mul_eq_zero.mp b).elim id id, mul_zero]
  · right
    rw [e, sub_eq_zero.mp b, mul_one]

theorem twoChanges (d d' d'' : K) (hc : (3:K)=0) (h : d=1)
    (a : d'-d=1) (b : d''-d'=1) : d''=0 := by
  linear_combination h+a+b+hc

#print axioms dualEvaluation
#print axioms strictTerm
#print axioms orderedErrors
#print axioms firstRadius
#print axioms aboveSecond
#print axioms centralWeights
#print axioms satelliteWeights
#print axioms gap
#print axioms endpoint
#print axioms noCompletion
#print axioms edgeCase
#print axioms twoChanges
end CACluster
