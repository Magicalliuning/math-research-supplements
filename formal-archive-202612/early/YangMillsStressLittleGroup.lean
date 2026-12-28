import Mathlib

/-! Finite-dimensional stabilizer calculations for a symmetric stress–scalar
spectral density in signature (+---). The null basis is (k,e1,e2,n), k·n=1. -/
namespace YangMillsStressLittleGroup
open Matrix
noncomputable section
abbrev Four := Fin 4
abbrev M := Matrix Four Four ℂ

private theorem fin01 : (0 : Four) ≠ 1 := by decide
private theorem fin02 : (0 : Four) ≠ 2 := by decide
private theorem fin03 : (0 : Four) ≠ 3 := by decide
private theorem fin10 : (1 : Four) ≠ 0 := by decide
private theorem fin12 : (1 : Four) ≠ 2 := by decide
private theorem fin13 : (1 : Four) ≠ 3 := by decide
private theorem fin20 : (2 : Four) ≠ 0 := by decide
private theorem fin21 : (2 : Four) ≠ 1 := by decide
private theorem fin23 : (2 : Four) ≠ 3 := by decide
private theorem fin30 : (3 : Four) ≠ 0 := by decide
private theorem fin31 : (3 : Four) ≠ 1 := by decide
private theorem fin32 : (3 : Four) ≠ 2 := by decide
attribute [local simp] fin01 fin02 fin03 fin10 fin12 fin13 fin20 fin21 fin23 fin30 fin31 fin32

def nullMetric : M := fun i j =>
  if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then 1 else if i=j ∧ (i=1 ∨ i=2) then -1 else 0
def shearX : M := fun i j =>
  if i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=3) then 1 else if i=0 ∧ j=3 then 1/2 else 0
def shearY : M := fun i j =>
  if i=j ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=3) then 1 else if i=0 ∧ j=3 then 1/2 else 0

theorem null_isometries :
    shearX.transpose * nullMetric * shearX = nullMetric ∧
    shearY.transpose * nullMetric * shearY = nullMetric := by
  have enum : ∀ i : Four, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  constructor <;> ext i j <;> rcases enum i with rfl|rfl|rfl|rfl <;>
    rcases enum j with rfl|rfl|rfl|rfl <;>
    norm_num [shearX,shearY,nullMetric,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply]

/-- Conserved contravariant density has zero n-row and n-column. Two
individual null rotations already force its full Lorentz trace to vanish. -/
theorem null_trace (A : M) (lastRow : ∀ j, A 3 j=0) (lastCol : ∀ i, A i 3=0)
    (hx : shearX*A*shearX.transpose=A) (hy : shearY*A*shearY.transpose=A) :
    A 0 3 + A 3 0 - A 1 1 - A 2 2=0 := by
  have x := congrArg (fun B : M => B 0 1) hx
  have y := congrArg (fun B : M => B 0 2) hy
  simp only [Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] at x
  norm_num [shearX,lastRow,lastCol] at x
  simp only [Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] at y
  norm_num [shearY,lastRow,lastCol] at y
  rw [lastCol,lastRow]
  linear_combination -x-y

def turn : M := fun i j => if (i=0 ∧ j=0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=1) then 1 else 0

/-- In the rest frame a cyclic rotation suffices for equality of the
three spatial diagonal entries; no normalization by a shell atom. -/
theorem rest_diagonal (A : M) (zeroTime : A 0 0=0)
    (rot : turn*A*turn.transpose=A) (traceOne : A 0 0-A 1 1-A 2 2-A 3 3=1) :
    A 1 1=-(1/3) := by
  have x := congrArg (fun B : M => B 1 1) rot
  have y := congrArg (fun B : M => B 2 2) rot
  simp only [Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] at x y
  norm_num [turn] at x y
  rw [zeroTime] at traceOne
  linear_combination -traceOne/3 - 2*x/3 - y/3

/-- Boost of the 00 entry for a massive stress–trace mixed spectral density,
written without dividing by the invariant mass squared. -/
theorem boosted_entry {s r u : ℝ} (m : ℂ) (h : (s:ℂ)*m=(s-u^2)/3)
    (mass : u^2-r^2=s) : 3*(s:ℂ)*m=-(r:ℂ)^2 := by
  have eqn : (u:ℂ)^2-(r:ℂ)^2=(s:ℂ) := by exact_mod_cast mass
  linear_combination 3*h - eqn

/-- Positivity of the 00/trace Gram minor gives a measure-density bound
with no division by the trace density at its zeros. -/
theorem gram_bound {s r t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (z : ℂ)
    (mix : (3*s:ℝ)*z= -((r^2*t:ℝ):ℂ))
    (pos : ‖z‖^2 ≤ e*t) :
    r^4*t ≤ 9*s^2*e := by
  by_cases hzero : t=0
  · subst t
    rw [mul_zero]
    positivity
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  have eqn := congrArg (fun v : ℂ => ‖v‖^2) mix
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,mul_pow,sq_abs] at eqn
  have hp := mul_le_mul_of_nonneg_left pos (sq_nonneg (3*s))
  apply (le_of_mul_le_mul_right · ht')
  nlinarith [eqn,hp]
end
end YangMillsStressLittleGroup
