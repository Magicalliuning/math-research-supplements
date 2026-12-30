import YangMillsLocalSpectralSeed
import Mathlib

namespace YangMillsFaithfulInfrared
open MeasureTheory Set YangMillsLocalSpectralSeed
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped ENNReal
noncomputable section

/-- Sum the native per-word estimates with the very same positive weights
used for faithfulness, without asserting a bound on all unit vectors. -/
theorem weighted_window {H : HilbertSpace} (P : EnergyMomentumMeasure H)
    (v : ℕ → H.carrier) (c M : ℕ → ℝ≥0∞) {s : Set Spacetime} (hs : MeasurableSet s)
    (u : ℝ≥0∞) (major : ∀ j, (P.diagonal (v j)) s ≤ M j * u)
    (norm : (∑' j, c j * M j) ≤ 1) : seed P v c s ≤ u := by
  rw [seed,Measure.sum_apply _ hs]
  calc
    _ ≤ ∑' j, (c j*M j)*u := ENNReal.tsum_le_tsum fun j => by
      rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (major j) bot_le
    _ = (∑' j, c j*M j)*u := ENNReal.tsum_mul_right
    _ ≤ u := by simpa using mul_le_mul_of_nonneg_right norm (show 0 ≤ u from bot_le)
end
end YangMillsFaithfulInfrared
