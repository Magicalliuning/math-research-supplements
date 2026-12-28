import YangMillsBulkResponse
import YangMillsNeutralCovariance
import YangMillsResponseWitness
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsBulkResponse YangMillsShiftedResolvent YangMillsNeutralSource
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
variable {g : GaugeGroup}

example (C : WilsonFamily g) (W : WilsonRegularity C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+), (∫ t in Ioi (C.beta N p), bulkSusceptibility C l t) < ε :=
  running_tail C W hε

example (C : WilsonFamily g) (l : ℕ+) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (bulkSusceptibility C l) (Ioi a) ∧
      (∫ t in Ioi a, bulkSusceptibility C l t) = energyDensity C l a :=
  susceptibility_tail C l ha

example (C : WilsonFamily g) (W : WilsonRegularity C) {ε R : ℝ} (he : 0 < ε) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (J : Face l → ℂ), mass J ≤ R →
    ∀ F : Configuration g l → ℂ, Measurable F → (∀ U, ‖F U‖ ≤ 1) →
      ‖connected C (C.beta N p) J F‖ < ε := running_connected C W hR he

example (C : WilsonFamily g) {l : ℕ+} {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ)
    (diss : ∀ p, (J p).re ≤ 0) (F : Configuration g l → ℂ)
    (mf : Measurable F) (bf : ∀ U, ‖F U‖ ≤ 1) :
    ‖connected C t J F‖ ≤ 4 * ∑ p, ‖J p‖ * ∫ U, cost U p ∂wilsonLaw g l t C.haar :=
  dissipative_connected C ht J diss F mf bf

example {C : WilsonFamily g} (T : Hierarchy C) (R : T.Reconstructed)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
      ∀ w : List (T.labels.carrier × YangMills.TestFunction), ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((s+m)^(n+1)/(n.factorial:ℝ)) *
          timeIntegral (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1) s n ≤ K :=
  band_iff_time_integrals T R hs hm

example {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (YangMillsResponseWitness.spectrum b) ∧
    (∫⁻ E, ENNReal.ofReal E⁻¹ ∂YangMillsResponseWitness.spectrum b) = ENNReal.ofReal b ∧
    ∀ m : ℝ, 0 < m → 0 < YangMillsResponseWitness.spectrum b (Ioo 0 m) :=
  ⟨YangMillsResponseWitness.normalized hb,YangMillsResponseWitness.static hb,
    fun _ hm => YangMillsResponseWitness.every_band hb hm⟩
end
#print axioms YangMillsBulkResponse.mean_deriv
#print axioms YangMillsBulkResponse.susceptibility_sum
#print axioms YangMillsBulkResponse.susceptibility_nonneg
#print axioms YangMillsBulkResponse.energy_density_small
#print axioms YangMillsBulkResponse.susceptibility_tail
#print axioms YangMillsBulkResponse.running_tail
#print axioms YangMillsShiftedResolvent.band_iff_powers
#print axioms YangMillsShiftedResolvent.same_hierarchy_iff
#print axioms YangMillsShiftedResolvent.gamma_kernel
#print axioms YangMillsShiftedResolvent.timeIntegral_eq
#print axioms YangMillsShiftedResolvent.power_eq_timeIntegral
#print axioms YangMillsShiftedResolvent.band_iff_time_integrals
#print axioms YangMillsNeutralSource.loss_bound
#print axioms YangMillsNeutralSource.running_loss
#print axioms YangMillsNeutralSource.partition_close
#print axioms YangMillsNeutralSource.running_zero_free
#print axioms YangMillsNeutralSource.connected_le_loss
#print axioms YangMillsNeutralSource.running_connected
#print axioms YangMillsNeutralSource.dissipative_loss
#print axioms YangMillsNeutralSource.dissipative_connected
#print axioms YangMillsResponseWitness.correlation
#print axioms YangMillsResponseWitness.normalized
#print axioms YangMillsResponseWitness.static
#print axioms YangMillsResponseWitness.every_band
#print axioms YangMillsResponseWitness.finite_tests
