import WickDiagonal
import CubicScalar

/-! Change just the first local eigenbasis, so that the other marginal
is unchanged. The contraction e, the trace and the purity are invariant. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate Kronecker
namespace Qutrit.Wick

def rotate (U : Small) (W : Big) : Big := Zeta2.rowMap U W

theorem rot_ket (U : Small) (x y : C) :
    (U ⊗ₖ (1 : Small)) *ᵥ ket x y = ket (U *ᵥ x) y := by
  funext ⟨i,j⟩
  change Zeta2.move U (ket x y) (i,j) = _
  rw [Zeta2.move_apply]
  simp only [ket, mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem rotate_pos {W : Big} (h : BlockPositive W) (U : Small) :
    BlockPositive (rotate U W) := by
  let K := U ⊗ₖ (1 : Small)
  have he : Kᴴ = Uᴴ ⊗ₖ (1 : Small) := by unfold K; rw [conjTranspose_kronecker,conjTranspose_one]
  constructor
  · change (K*W*Kᴴ).IsHermitian
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      h.1.eq,Matrix.mul_assoc]
  · intro x y
    change 0 ≤ (star (ket x y) ⬝ᵥ ((K*W*Kᴴ) *ᵥ _)).re
    rw [← mulVec_mulVec,← mulVec_mulVec,U117.adjoint_inner K,he,rot_ket]
    exact h.2 _ _

theorem rotate_trace {U : Small} (hu : Uᴴ*U = 1) (W : Big) :
    (rotate U W).trace = W.trace := by
  rw [rotate,Zeta2.rowMap,trace_mul_cycle,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,hu,Matrix.one_mul,one_kronecker_one,Matrix.one_mul]

theorem rotate_product {U : Small} (hu : Uᴴ*U = 1) (W M : Big) :
    rotate U W * rotate U M = rotate U (W*M) := by
  let K := U ⊗ₖ (1 : Small)
  have he : Kᴴ*K = 1 := by
    unfold K
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu,Matrix.one_mul,
      one_kronecker_one]
  change (K*W*Kᴴ)*(K*M*Kᴴ) = K*(W*M)*Kᴴ
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Kᴴ,he,one_mul]

theorem margA_rotate (U : Small) (W : Big) : marginalA (rotate U W) = U*marginalA W*Uᴴ := by
  ext i j
  simp only [marginalA,of_apply,Matrix.trace,diag_apply,sub,rotate,Zeta2.rowMap_entry,
    Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]

theorem margB_rotate {U : Small} (hu : Uᴴ*U = 1) (W : Big) :
    marginalB (rotate U W) = marginalB W := by
  ext i j
  have he (k l : T) : (∑ r, U r k * star (U r l)) = if l = k then 1 else 0 := by
    have hh := congrArg (fun A : Small => A l k) hu
    simpa [mul_apply,Matrix.one_apply,mul_comm] using hh
  simp only [marginalB,Matrix.sum_apply,sub,of_apply,rotate,Zeta2.rowMap_entry,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  have hterm (k : T) : (∑ r, U r k * W (k,i) (l,j) * star (U r l)) =
      (if l=k then 1 else 0) * W (k,i) (l,j) := by
    rw [← he,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp_rw [hterm]
  simp

theorem both_trace (W : Big) :
    both W = (W * (marginalA W ⊗ₖ marginalB W)).trace := by
  rw [both_sum,Matrix.trace,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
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

theorem both_rotate {U : Small} (hu : Uᴴ*U=1) (W : Big) :
    both (rotate U W) = both W := by
  have he := Zeta2.rowMap_product U (marginalA W) (marginalB W)
  rw [both_trace,margA_rotate,margB_rotate hu,← he]
  change (rotate U W * rotate U _).trace = _
  rw [rotate_product hu,rotate_trace hu,both_trace]

#print axioms both_rotate
end Qutrit.Wick
