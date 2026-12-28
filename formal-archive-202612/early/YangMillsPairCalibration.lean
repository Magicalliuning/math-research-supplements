import Mathlib

namespace YangMillsPairCalibration
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Rest-frame columns for three infinitesimal boosts of the first
momentum and an axial boost of the second, with time in the last row. -/
def boostMinor (E k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![E,0,0,E; 0,E,0,0; 0,0,E,0; k,0,0,-k]

theorem boost_minor_det (E k : ℝ) : (boostMinor E k).det = -2*E^3*k := by
  rw [Matrix.det_succ_row (i:=(1 : Fin 4)),Fin.sum_univ_four]
  have minor : (boostMinor E k).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove =
      !![E,0,E;0,E,0;k,0,-k] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [minor]
  simp [boostMinor,Matrix.det_fin_three]
  ring

theorem boost_minor_nonzero {E k : ℝ} (he : 0 < E) (hk : 0 < k) :
    (boostMinor E k).det ≠ 0 := by rw [boost_minor_det]; positivity

/-- The radial derivative of E₁+E₂ supplies the Jacobian for two
three-dimensional orbit measures at a timelike rest momentum. -/
theorem rest_jacobian {k a b : ℝ} (hk : 0<k) (ha : 0<a) (hb : 0<b) :
    (4*Real.pi*k^2/(4*a*b))/(k/a+k/b) = Real.pi*k/(a+b) := by
  field_simp
  ring

/-- Beta integral constant for the high-energy pair calibration.
The sum equals the integral of r²(1-r²)⁶ on the unit interval. -/
theorem uv_constant :
    4*((1/3:ℚ)-6/5+15/7-20/9+15/11-6/13+1/15)*(Nat.factorial 15:ℚ) =
      2^15*(Nat.factorial 6:ℚ)*(Nat.factorial 7:ℚ) := by norm_num [Nat.factorial]

end
end YangMillsPairCalibration
