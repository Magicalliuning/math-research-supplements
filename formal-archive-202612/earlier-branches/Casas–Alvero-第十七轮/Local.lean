import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat

open Polynomial
namespace CADelete

theorem alternating (n k : ℕ) :
    ∑ i ∈ Finset.range (k+1), (-1:ℤ)^i * (n+1).choose i =
      (-1:ℤ)^k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

theorem weighted (n k : ℕ) :
    ∑ i ∈ Finset.range (k+2), (-1:ℤ)^i * (1-(i:ℤ)) * (n+2).choose i =
      (-1:ℤ)^(k+1) * ((n+1).choose (k+1) : ℤ) -
        (-1:ℤ)^(k+1) * (n+2 : ℤ) * n.choose k := by
  have h : ∀ i : ℕ,
      (-1:ℤ)^(i+1) * (i+1 : ℤ) * (n+2).choose (i+1) =
        -(n+2 : ℤ) * ((-1:ℤ)^i * (n+1).choose i) := by
    intro i
    have he : ((n+2:ℤ) * (n+1).choose i) =
        ((n+2).choose (i+1) : ℤ) * (i+1:ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n+1) i
    rw [pow_succ]
    linear_combination (-1:ℤ)^i * he
  simp_rw [show ∀ i : ℕ, (-1:ℤ)^i * (1-(i:ℤ)) * (n+2).choose i =
      (-1:ℤ)^i * (n+2).choose i - (-1:ℤ)^i * i * (n+2).choose i from
      fun i => by ring]
  rw [Finset.sum_sub_distrib, alternating (n+1) (k+1),
      Finset.sum_range_succ' (n := k+1)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  simp_rw [h]
  rw [← Finset.mul_sum, alternating, pow_succ]
  ring

variable {K : Type*} [Field K]

theorem preservesRow (A B : K[X]) (c z : K) (i : ℕ)
    (a : (hasseDeriv i A).eval z = 0) (b : (hasseDeriv i B).eval z = 0) :
    (hasseDeriv i (A+c • B)).eval z = 0 := by
  rw [map_add,map_smul,eval_add,← C_mul',eval_mul,eval_C,a,b,mul_zero,add_zero]

theorem endpointUnique (A B : K[X]) (b : B.eval 1 ≠ 0) (c : K) :
    (A+c • B).eval 1 = 0 ↔ c = -A.eval 1 / B.eval 1 := by
  rw [eval_add,← C_mul',eval_mul,eval_C,eq_div_iff b,add_comm]
  exact add_eq_zero_iff_eq_neg

theorem lowNumerator (n q i j : K) :
    (n*q+1)*j*(n-i)*(n-i-1) - n*((n-i)*q+1)*(n-1)*(j-i) =
    i*((n-1-j)*(n*(n-i)*q+2*n-i-1) - (n-1)*(n-i-1)) := by ring

theorem endpointNumerator (q L : K) :
    (q^2+1)*L*(q-2)-q*((q-1)*q+1)*(L-1) =
    (q^2+2)*(q-1-L)-(q-2) := by ring

theorem lastCoefficient (n q r : K) :
    n*(q+1)*(q-r) - (n*q+1)*(q+1-r) = -(n*r+q+1-r) := by ring

theorem noDoubleRoot (b : ℕ) (a u x : K) (unit : u ≠ 0)
    (sep : (b : K) ≠ 1) (h : a*x^b+u=0) :
    (b : K)*a*x^b + u ≠ 0 := by
  intro e
  have he : ((b:K)-1)*u=0 := by linear_combination (b:K)*h-e
  exact mul_ne_zero (sub_ne_zero.mpr sep) unit he

theorem criticalPoint (q y r : K) (h : r*(y+q)+y=0) :
    (r+1)*y = -r*q := by linear_combination h

theorem finiteGap (q : ℚ) (h : 4 ≤ q) :
    (q^2+1)*(q-2) < (q-1)*q*(q+1) := by nlinarith

#print axioms alternating
#print axioms weighted
#print axioms preservesRow
#print axioms endpointUnique
#print axioms lowNumerator
#print axioms endpointNumerator
#print axioms lastCoefficient
#print axioms noDoubleRoot
#print axioms criticalPoint
#print axioms finiteGap
end CADelete
