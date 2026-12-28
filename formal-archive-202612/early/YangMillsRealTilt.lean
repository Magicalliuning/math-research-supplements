import Mathlib

namespace YangMillsRealTilt
open Set MeasureTheory Filter
noncomputable section

/-- Moment bound for the scalar spectral probability of a normalized bump
in a positive killed transfer operator. -/
theorem survival {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (t : X → ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (ht : ∀ᵐ x ∂μ, 0 ≤ t x)
    (hi : Integrable t μ) (hp : Integrable (fun x => (t x)^n) μ)
    (rayleigh : r ≤ ∫ x, t x ∂μ) : r^n ≤ ∫ x, (t x)^n ∂μ := by
  apply (pow_le_pow_left₀ hr rayleigh n).trans
  exact (convexOn_pow n).map_integral_le (continuous_id.pow n).continuousOn isClosed_Ici ht hi hp

/-- A lower pressure bound controls the lower tail under the corresponding
real tilt, with the same action in its numerator and denominator. -/
theorem lower_tail {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (hS : Measurable S) {z a b : ℝ} (hz : 0 ≤ z)
    (pressure : Real.exp b ≤ ∫ x, Real.exp (z*S x) ∂μ) :
    (∫ x in {x | S x ≤ a}, Real.exp (z*S x) ∂μ) /
      (∫ x, Real.exp (z*S x) ∂μ) ≤ Real.exp (z*a-b) := by
  let A := {x | S x ≤ a}
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  have hZ := (Real.exp_pos _).trans_le pressure
  have bound : (∫ x in A, Real.exp (z*S x) ∂μ) ≤ Real.exp (z*a) := by
    calc
      _ ≤ ∫ _ in A, Real.exp (z*a) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le) (integrable_const _)
        exact (ae_restrict_mem hA).mono fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hz)
      _ ≤ ∫ _ : X, Real.exp (z*a) ∂μ := setIntegral_le_integral (integrable_const _) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = _ := by simp
  rw [Real.exp_sub]
  exact div_le_div₀ (Real.exp_pos _).le bound (Real.exp_pos _) pressure

end
end YangMillsRealTilt
