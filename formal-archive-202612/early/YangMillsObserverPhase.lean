import YangMillsObserverGap
import YangMillsLocalSpectralSeed

namespace YangMillsObserverPhase
open MeasureTheory Set YangMillsObserverGap YangMillsLocalSpectralSeed
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped ENNReal
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}
variable {I : Type*} [TopologicalSpace I] [MeasurableSpace I]

/-- It suffices that every seed's mixed detector vanishes. Only per-word
continuity is needed. There is no uniformity assumption over phases or words. -/
theorem band_of_mixed_zeros (T : WightmanTheory H L) (w : T.W0)
    (phaseMeasure : Measure I) [phaseMeasure.IsOpenPosMeasure] (selected : I)
    (v : ℕ → H.carrier) (c : ℕ → ℝ≥0∞) (hc : ∀ n, c n ≠ 0)
    (dense : Dense (Submodule.span ℂ (range v) : Set H.carrier))
    {m : ℝ} (hm : 0 < m) (k : Spacetime → ℝ)
    (kp : ∀ p ∈ collar m, 0 < k p)
    (ki : ∀ j, Integrable k (T.energyMomentum.diagonal (v j)))
    (kn : ∀ j, 0 ≤ᵐ[T.energyMomentum.diagonal (v j)] k)
    (rho : ℕ → I → ℝ) (cont : ∀ j, Continuous (rho j))
    (pos : ∀ j, 0 ≤ᵐ[phaseMeasure] rho j) (integr : ∀ j, Integrable (rho j) phaseMeasure)
    (read : ∀ j, rho j selected = ∫ p, k p ∂T.energyMomentum.diagonal (v j))
    (mixed : ∀ j, ∫ i, rho j i ∂phaseMeasure = 0) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  apply (band_iff_collar T w hm).mpr
  apply (null_iff _ v c hc dense (collar_open m).measurableSet).mp
  rw [seed, Measure.sum_apply _ (collar_open m).measurableSet, ENNReal.tsum_eq_zero]
  intro j
  have ae := (integral_eq_zero_iff_of_nonneg_ae (pos j) (integr j)).mp (mixed j)
  have eqn := congrFun (Measure.eq_of_ae_eq ae (cont j) continuous_const) selected
  have zero : k =ᵐ[T.energyMomentum.diagonal (v j)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (kn j) (ki j)).mp ((read j).symm.trans eqn)
  have null := measure_mono_null (t := {p | k p ≠ 0}) (fun p (hp : p ∈ collar m) => (kp p hp).ne') (ae_iff.mp zero)
  simp [Measure.smul_apply, null]
end
end YangMillsObserverPhase
