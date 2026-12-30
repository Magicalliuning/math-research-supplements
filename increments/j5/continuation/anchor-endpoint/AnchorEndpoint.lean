import WeakAnchored
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Counterexample to relaxing the lower strict threshold in the
abstract anchored test. The family S is explicitly defined and is
not the product-vector family of the two-qutrit problem. -/
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace Qutrit.WeakProjection.Endpoint
abbrev I := Fin 3

def diag3 (a b c : ℝ) : Mat I := Matrix.diagonal fun i => ((![a,b,c] i : ℝ) : ℂ)
def S : Set (Vec I) := {v | Complex.normSq (v 1) ≤ 25 * Complex.normSq (v 0)}
def z : Vec I := ![1,0,0]
def s : Vec I := ![1,5,0]
def X : Mat I := diag3 0 (6/7) (1/7)
def W : Mat I := diag3 (5/6) (-(1/30)) (1/5)
def Z : Mat I := diag3 26 (-1) 1

theorem herm (a b c : ℝ) : (diag3 a b c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j <;> simp [diag3,h,Ne.symm]

theorem energy (a b c : ℝ) (v : Vec I) :
    (star v ⬝ᵥ (diag3 a b c *ᵥ v)).re =
    a * Complex.normSq (v 0) + b * Complex.normSq (v 1) + c * Complex.normSq (v 2) := by
  have he (x : ℂ) (r : ℝ) :
      (star x * ((r : ℂ) * x)).re = r * Complex.normSq x := by
    rw [mul_left_comm,Complex.star_def,mul_comm (conj x) x,Complex.mul_conj]
    simp
  simp only [diag3,dotProduct,mulVec_diagonal,Fin.sum_univ_three,Pi.star_apply,
    Complex.add_re,he]
  rfl

theorem payment (A : Mat I) :
    pay X A = (6 * (A 1 1).re + (A 2 2).re) / 7 := by
  rw [pay,X,diag3,Matrix.trace,Fin.sum_univ_three]
  simp only [diag_apply,diagonal_mul,Complex.add_re,Complex.re_ofReal_mul]
  change 0 * (A 0 0).re + 6/7 * (A 1 1).re + 1/7 * (A 2 2).re = _
  ring

theorem detection : Detected S X := by
  refine ⟨Z,⟨herm _ _ _,?_⟩,?_⟩
  · intro v hv
    change Complex.normSq (v 1) ≤ 25 * Complex.normSq (v 0) at hv
    rw [Z,energy]
    linarith [Complex.normSq_nonneg (v 0),Complex.normSq_nonneg (v 2)]
  · rw [payment]
    change (6 * ((-1 : ℝ) : ℂ).re + ((1 : ℝ) : ℂ).re) / 7 < 0
    norm_num

theorem baseline : Test S W := by
  refine ⟨herm _ _ _,?_⟩
  intro v hv
  change Complex.normSq (v 1) ≤ 25 * Complex.normSq (v 0) at hv
  rw [W,energy]
  linarith [Complex.normSq_nonneg (v 2)]

theorem zero_ray : pay X (ray z) = 0 := by
  rw [payment]
  simp [ray,vecMulVec_apply,z,Matrix.cons_val_two]

theorem weak_all (r : ℝ) (hr : 0 ≤ r) : Anchored S z X (1/5) r := by
  intro C hC ht ha
  have hz (i : I) : C i 0 = 0 := by
    have h := congrFun hC.2.1 i
    simpa [z,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] using h
  have h01 : C 0 1 = 0 := by rw [← hC.1.apply,hz,star_zero]
  have hs : s ∈ S := by
    change Complex.normSq (s 1) ≤ 25 * Complex.normSq (s 0)
    norm_num [s,Complex.normSq_apply]
  have hq := ha.2 s hs
  have hc : (star s ⬝ᵥ (C *ᵥ s)).re = 25 * (C 1 1).re := by
    norm_num [s,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two,hz,h01,Complex.mul_re]
    ring
  have hp : (star s ⬝ᵥ (ray z *ᵥ s)).re = 1 := by
    norm_num [ray,z,s,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two,vecMulVec_apply]
  rw [add_mulVec,dotProduct_add,Complex.add_re,hp,smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.re_ofReal_mul,hc] at hq
  rw [Matrix.trace,Fin.sum_univ_three,diag_apply,diag_apply,diag_apply,hz,
    Complex.add_re,Complex.add_re,Complex.zero_re] at ht
  rw [zero_ray,zero_add,payment]
  exact mul_nonneg hr (by linarith only [hq,ht])

/-- The lower slope equals 1/5, the upper one is 1/4, and μ = 5/6.
All other hypotheses, including a strict detector, hold. -/
theorem lower_equality_fails :
    X.PosSemidef ∧ X.trace.re = 1 ∧ Detected S X ∧ star z ⬝ᵥ z = 1 ∧
    Test S W ∧ W.trace.re = 1 ∧ W *ᵥ z = ((5/6 : ℝ) : ℂ) • z ∧
    (5/6 : ℝ) < 1 ∧ (1+1/5 : ℝ)*(5/6) = 1 ∧ 1 < (1+1/4 : ℝ)*(5/6) ∧
    Anchored S z X (1/5) (1/4) ∧ pay X W = 0 := by
  refine ⟨?_,?_,detection,?_,baseline,?_,?_,by norm_num,by norm_num,by norm_num,
    weak_all _ (by norm_num),?_⟩
  · apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff,Matrix.cons_val_two]
  · norm_num [X,diag3,trace_diagonal,Fin.sum_univ_three,Matrix.cons_val_two]
  · norm_num [z,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  · norm_num [W,diag3,trace_diagonal,Fin.sum_univ_three,Matrix.cons_val_two]
  · funext i
    fin_cases i <;> norm_num [W,diag3,mulVec_diagonal,z,Matrix.cons_val_two]
  · rw [payment]
    change (6 * ((-(1/30) : ℝ) : ℂ).re + ((1/5 : ℝ) : ℂ).re) / 7 = 0
    norm_num

#print axioms weak_all
#print axioms lower_equality_fails
end Qutrit.WeakProjection.Endpoint
