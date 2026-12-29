import WickFunctional
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Contract a quadratic form at a complex vector on one factor.
The only positivity assumption concerns products of complex vectors. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
namespace Qutrit.Wick

abbrev Small := Matrix T T ℂ
abbrev Big := Matrix (T × T) (T × T) ℂ

def sub (W : Big) (i j : T) : Small := Matrix.of fun k l => W (i,k) (j,l)
def slice (W : Big) (v : C) : Small := Matrix.of fun i j => qform (sub W i j) v
def ket (u v : C) : T × T → ℂ := fun i => u i.1 * v i.2

def BlockPositive (W : Big) : Prop :=
  W.IsHermitian ∧ ∀ u v : C, 0 ≤ (star (ket u v) ⬝ᵥ (W *ᵥ ket u v)).re

theorem slice_pair (W : Big) (u v : C) :
    star u ⬝ᵥ (slice W v *ᵥ u) = star (ket u v) ⬝ᵥ (W *ᵥ ket u v) := by
  simp only [slice,sub,qform,dotProduct,mulVec,ket,of_apply,Pi.star_apply,
    Fintype.sum_prod_type,star_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem slice_herm {W : Big} (h : W.IsHermitian) (v : C) :
    (slice W v).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [slice,sub,qform,mulVec,dotProduct,of_apply,Pi.star_apply,
    star_sum,star_mul,star_star,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [h.apply]
  ring

theorem slice_pos {W : Big} (h : BlockPositive W) (v : C) : (slice W v).PosSemidef := by
  have hh := slice_herm h.1 v
  apply PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro u
  have he : star u ⬝ᵥ (slice W v *ᵥ u) = star (star u ⬝ᵥ (slice W v *ᵥ u)) := by
    conv_lhs => rw [Matrix.star_dotProduct, star_mulVec, hh.eq, ← dotProduct_mulVec]
  apply Complex.nonneg_iff.mpr
  refine ⟨by rw [slice_pair]; exact h.2 u v,?_⟩
  have hi := congrArg Complex.im he
  simp at hi
  linarith

theorem det_trace (X : Small) :
    6 * X.det = X.trace^3 - 3 * X.trace * (X*X).trace + 2*(X*X*X).trace := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,Fin.sum_univ_three]
  ring!

theorem slice_det {W : Big} (h : BlockPositive W) :
    0 ≤ (moment (fun v => 6 * (slice W v).det)).re := by
  apply moment_re_nonneg
  intro v
  exact (Complex.nonneg_iff.mp
    (mul_nonneg (by norm_num : (0 : ℂ) ≤ 6) (slice_pos h v).det_nonneg)).1

#print axioms slice_det
end Qutrit.Wick
