import YangMillsMatrixBalls
import YangMillsWilsonTransfer
import Mathlib

namespace YangMillsRadialClock
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMatrixBalls YangMillsPlaquette YangMillsWilsonTransfer MeasureTheory
noncomputable section

/-- In Frobenius coordinates the native one-edge kinetic weight is the
ordinary Euclidean Gaussian between two points of the representation orbit. -/
theorem gaussian_weight {g : GaugeGroup} (β : ℝ) (x : g.image) :
    incrementWeight β x =
      Real.exp (-β * ((chord x⁻¹ 1)^2 / (2*((g.n+1:ℕ):ℝ)))) := by
  rw [chord_penalty]
  have nz : (2*((g.n+1:ℕ):ℝ)) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ nz]
  rfl

/-- The linear bridge mean stays inside the ball containing its endpoints. -/
theorem bridge_radius {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x y z : X) {t R : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(1-t) • x+t • y+z‖ ≤ R+‖z‖ := by
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)]
  have h := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hy ht)
  linarith only [h]

/-- A uniform radial-square upper bound gives a lower bound on the full
inverse-square clock. The time interval uses its unit probability measure. -/
theorem clock_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (rad : X → ℝ) {B : ℝ}
    (hp : ∀ᵐ x ∂μ, 0 < rad x) (cap : ∀ᵐ x ∂μ, (rad x)^2 ≤ B)
    (intg : Integrable (fun x => ((rad x)^2)⁻¹) μ) :
    B⁻¹ ≤ ∫ x, ((rad x)^2)⁻¹ ∂μ := by
  have h := integral_mono_ae (integrable_const (μ:=μ) B⁻¹) intg
    ((hp.and cap).mono (fun x hx => inv_anti₀ (sq_pos_of_pos hx.1) hx.2))
  simpa using h

/-- A bridge with no coordinate excursion larger than this threshold has
angular clock at least a/β. The square root parameter is explicit. -/
theorem radius_threshold {r b d : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hd : 0 ≤ d) (bd : r+d ≤ r/b) :
    b^2/r^2 ≤ ((r+d)^2)⁻¹ := by
  rw [←one_div,div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos (by linarith))]
  have m := (le_div_iff₀ hb).mp bd
  have sq := (sq_le_sq₀ (mul_nonneg (by linarith) hb.le) hr.le).mpr m
  nlinarith only [sq]

end
end YangMillsRadialClock
