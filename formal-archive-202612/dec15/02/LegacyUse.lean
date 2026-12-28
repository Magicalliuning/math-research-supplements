import Mathlib
import CloningScalar
import CloningCompression
import CloningDominance

namespace JointPrice
open Matrix
open scoped MatrixOrder ComplexOrder

/-- The coefficient comes from the separate finite Schur identity in lift.ts. -/
theorem exterior_sign (s : ℝ) (h : s^3-2*s^2-17*s+2 = 0) (h5 : 5 < s) :
    (898+s-41*s^2)/128 < -1 := by
  have u := CloningScalar.root_window s h h5
  nlinarith [u.1, u.2]

/-- For a label projection, the same scale works for its two simultaneous input columns.
    This controls one projection only and does not supply common prices. -/
theorem compressed_pair {A I J : Type*}
    [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
    (P : Matrix A A ℂ) (F : Matrix A I ℂ) (G : Matrix A J ℂ)
    (hp : Pᴴ=P) (hproj : P*P=P) (hcol : F*Fᴴ+G*Gᴴ ≤ 1)
    (β : ℝ) (hβ : 1 ≤ β) :
    let C := Fᴴ * P * F
    let T := (1+(β-1) • C)⁻¹
    let L := T * (Fᴴ * P * G)
    let R := T * C
    L*Lᴴ + (2*β-1) • (R*Rᴴ) ≤ C := by
  have a := CloningCompression.projection_bound P F G hp hproj hcol
  exact (CloningDominance.filter_bound β hβ _ _ a.1 a.2.2).2.2

#print axioms exterior_sign
#print axioms compressed_pair
end JointPrice
