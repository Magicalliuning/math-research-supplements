import Mathlib

open Matrix
namespace AngleAdjoint

variable {n m k : Type} [Fintype n]

theorem difference (Y : Matrix n n ℝ) (G K : Matrix m n ℝ)
    (h : Yᵀ = Y) :
    (G-K)*Y*Gᵀ = (G*Y*Gᵀ - (K*Y*Gᵀ)ᵀ)ᵀ := by
  simp only [transpose_sub, transpose_mul, transpose_transpose, h,
    Matrix.sub_mul, Matrix.mul_assoc]

variable [Fintype m] [Fintype k] [DecidableEq n]

theorem spectral_row (Y : Matrix n n ℝ) (G K N : Matrix m n ℝ)
    (V : Matrix k n ℝ) (h : Yᵀ = Y)
    (iso : Vᵀ*V + Kᵀ*K + Nᵀ*N = 1) :
    (G-K)*Y*Vᵀ*(G*Vᵀ)ᵀ =
      (G*Y*Gᵀ - (K*Y*Gᵀ)ᵀ)ᵀ -
      ((G*Y*Kᵀ-K*Y*Kᵀ)*(K*Gᵀ)+(G*Y*Nᵀ-K*Y*Nᵀ)*(N*Gᵀ)) := by
  have step := congrArg (fun T : Matrix n n ℝ => (G-K)*Y*T*Gᵀ) iso
  rw [← difference Y G K h, eq_sub_iff_add_eq]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc] at step ⊢
  rw [← step]
  abel

#print axioms difference
#print axioms spectral_row
end AngleAdjoint
