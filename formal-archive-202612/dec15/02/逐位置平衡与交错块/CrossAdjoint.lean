import Mathlib

open Matrix
namespace CrossAdjoint

theorem local_order {m n : Type} [Fintype m] [Fintype n]
    (H : Matrix m m ℝ) (J : Matrix n n ℝ) (Y : Matrix m n ℝ) :
    (H*Y)ᵀ * (Y*Jᵀ) = Yᵀ * (Hᵀ * Y * Jᵀ) := by
  simp only [transpose_mul, Matrix.mul_assoc]

theorem expansion {m n : Type} [Fintype m] [Fintype n]
    (A H : Matrix m m ℝ) (B J : Matrix n n ℝ)
    (Y : Matrix m n ℝ) :
    (H*Y)ᵀ * (Y*Jᵀ) =
       (H*Y)ᵀ * (Y*Bᵀ) + (A*Y)ᵀ * (Y*Jᵀ) - (A*Y)ᵀ * (Y*Bᵀ) +
       Yᵀ * ((A-H)ᵀ * Y * (B-J)ᵀ) := by
  rw [← local_order (A-H) (B-J) Y]
  simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub]
  abel

theorem distinguish :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    trace (Nᵀ*Nᵀ) = 0 ∧ trace (N*Nᵀ) = 1 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

#print axioms local_order
#print axioms expansion
#print axioms distinguish
end CrossAdjoint
