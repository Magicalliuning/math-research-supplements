import Mathlib
namespace TiltedDirection
open Matrix
def X : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]
def H : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,0]
def Z : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;0,1]
def U := H * X * Z
def R (t : ℤ) := -t • (Z * X * H)
theorem coordinate : (U * Z) 0 1 = 1 ∧ (Uᵀ * Z) 0 1 = 0 := by
  decide
theorem directed (t : ℤ) : (R t)ᵀ = -t • (U * Z) := by
  unfold R
  rw [Matrix.transpose_smul]
  have h : (Z * X * H)ᵀ = U * Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
#print axioms coordinate
#print axioms directed
end TiltedDirection
