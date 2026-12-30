import YangMillsTraceEnergy
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

namespace YangMillsLocalSpectralSeed
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsTraceEnergy MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
variable {H : HilbertSpace}

def seed (P : EnergyMomentumMeasure H) (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞) :=
  Measure.sum (fun n => c n • P.diagonal (v n))

theorem null_iff (P : EnergyMomentumMeasure H) (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞)
    (pos : ∀ n, c n ≠ 0) (dense : Dense (Submodule.span ℂ (range v) : Set H.carrier))
    {B : Set Spacetime} (mb : MeasurableSet B) :
    seed P v c B = 0 ↔ P.projection B = 0 := by
  rw [seed,Measure.sum_apply _ mb,ENNReal.tsum_eq_zero]
  constructor
  · intro empty
    have kill (n : ℕ) : P.projection B (v n) = 0 := by
      have h := empty n
      rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at h
      have z := h.resolve_left (pos n)
      have normz := projection_norm P (v n) mb
      rw [Measure.real,z,ENNReal.toReal_zero] at normz
      exact norm_eq_zero.mp (by nlinarith)
    have incl : Submodule.span ℂ (range v) ≤ (P.projection B).ker :=
      Submodule.span_le.mpr <| by rintro _ ⟨n,rfl⟩; exact kill n
    ext1 x
    exact closure_minimal (show (Submodule.span ℂ (range v) : Set H.carrier) ⊆ (P.projection B).ker from incl)
      (P.projection B).isClosed_ker (dense x)
  · intro empty n
    rw [Measure.smul_apply,(YangMillsMomentumCovariance.zero_iff_null P mb).mp empty (v n),smul_zero]

theorem finite_seed (P : EnergyMomentumMeasure H) (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞)
    (mass : (∑' n, c n * P.diagonal (v n) univ) < ⊤) : IsFiniteMeasure (seed P v c) := by
  constructor
  simpa only [seed,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul] using mass
end
end YangMillsLocalSpectralSeed
