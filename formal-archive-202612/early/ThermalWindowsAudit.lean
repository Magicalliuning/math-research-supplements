import YangMillsHausdorff
import YangMillsPeriodicHeat
import YangMillsDampedWindows
import YangMillsPhaseWindows
import YangMillsThermalBridge
import YangMillsThermalCurvature
import YangMillsWilsonHeat
import YangMillsOrderedHeat
import YangMillsThermalMultiplicity
import YangMillsTransferOrder
import YangMillsPeriodicTransfer
import YangMillsWilsonGram
import YangMillsTimeStencil
import YangMillsSpectralBarycenter

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsDampedWindows YangMillsPeriodicHeat MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

example {ι : Type*} {G : Filter ι} (ν : ι → FiniteMeasure unitInterval) (μ : FiniteMeasure unitInterval) :
    Tendsto ν G (𝓝 μ) ↔ ∀ n, Tendsto (fun i => YangMillsHausdorff.moment (ν i) n) G
      (𝓝 (YangMillsHausdorff.moment μ n)) := YangMillsHausdorff.weak_iff_moments

example {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (R : T.Reconstructed)
    (w : List (T.labels.carrier × YangMills.TestFunction)) :
    ∀ᵐ E ∂(YangMillsInteriorWindows.wordEnergy T w : Measure ℝ), 0 ≤ E := wordEnergy_nonnegative T R w

example {L t u E : ℝ} (hu : 0 ≤ u) (hL : 0 < L-2*t-u) (hE : 0 ≤ E) :
    Real.exp (-(L-t-u)*E) - Real.exp (-(L-t)*E) ≤ (u/(L-2*t-u))*Real.exp (-t*E) :=
  (backward_scalar hu hL hE).2

example {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {o : ℕ → ℕ} (P : T.Properties o)
    (a : YangMillsPhaseInfrared.WilsonProbe C) :
    Tendsto (fun k : ℕ × ℕ => a.finiteReading k.2 (o k.1)) ((atTop : Filter ℕ).curry atTop)
      (𝓝 (a.limitReading T)) := YangMillsOrderedHeat.probe_limit P a

example (m : ℝ) (hm : 0 < m) : ∃ a : ℝ, 0 < a ∧ a < m ∧ ∃ c : ℝ≥0∞, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, c ≤ YangMillsThermalMultiplicity.forward N (Icc a a) :=
  YangMillsThermalMultiplicity.persistent_window m hm

example {ι : Type*} {G : Filter ι} [G.NeBot] {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (R : T.Reconstructed)
    (m : ℝ) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (σ : List (T.labels.carrier × YangMills.TestFunction) → ι → FiniteMeasure ℝ)
    (b : List (T.labels.carrier × YangMills.TestFunction) → ι → ℝ)
    (L : ι → ℝ) (hL : Tendsto L G atTop) (hb : ∀ w i, 0 ≤ b w i)
    (φ : List (T.labels.carrier × YangMills.TestFunction) → T.Character → FiniteMeasure unitInterval)
    (μ : List (T.labels.carrier × YangMills.TestFunction) → FiniteMeasure unitInterval)
    (continuousMoments : ∀ w n, Continuous (fun j => YangMillsHausdorff.moment (φ w j) n))
    (average : ∀ w n, (∫ j, YangMillsHausdorff.moment (φ w j) n ∂T.phaseMeasure) =
      YangMillsHausdorff.moment (μ w) n)
    (reads : ∀ w (n : ℕ), Tendsto (fun i => reading (σ w i) (b w i) (L i) (t+(n:ℝ)*τ)) G
      (𝓝 (YangMillsHausdorff.moment (μ w) n)))
    (selected : ∀ w, φ w T.selected = encoded t τ ht.le hτ.le (YangMillsInteriorWindows.wordEnergy T w))
    (infrared : ∀ w (a d : ℝ), 0 < a → a ≤ d → d < m →
      Tendsto (fun i => (σ w i : Measure ℝ) (Icc a d)) G (𝓝 0)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := YangMillsThermalBridge.band_of_averaged_periodic_windows T R m ht hτ σ b L hL hb φ μ continuousMoments average reads selected infrared

open YangMillsWilsonHeat YangMillsOrderedHeat ProbabilityTheory
example {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {T : Hierarchy C} (P : T.Properties o) (ho : StrictMono o) (m : ℝ)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (σ : List (T.labels.carrier × YangMills.TestFunction) → ℕ × ℕ → FiniteMeasure ℝ)
    (b : List (T.labels.carrier × YangMills.TestFunction) → ℕ × ℕ → ℝ) (hb : ∀ w i, 0 ≤ b w i)
    (K : List (T.labels.carrier × YangMills.TestFunction) → Kernel T.Character unitInterval)
    [∀ w, IsFiniteKernel (K w)]
    (hc : ∀ w n, Continuous (fun j => YangMillsHausdorff.moment (phaseMeasureOf (K w) j) n))
    (selected : ∀ w, phaseMeasureOf (K w) T.selected =
      YangMillsDampedWindows.encoded t τ ht.le hτ.le (YangMillsInteriorWindows.wordEnergy T w))
    (probes : ∀ w (n : ℕ) (ε : ℝ), 0 < ε → ∃ q : Bundle C,
      dist (evaluate q (fun a => a.limitReading T))
        (∫ j, YangMillsHausdorff.moment (phaseMeasureOf (K w) j) n ∂T.phaseMeasure) < ε ∧
      ∀ᶠ z : ℕ × ℕ in cutoffs,
        dist (YangMillsPeriodicHeat.reading (σ w z) (b w z) ((C.period (o z.1)).val : ℝ) (t+(n:ℝ)*τ))
          (evaluate q (fun a => a.finiteReading z.2 (o z.1))) < ε)
    (estimate : ∀ w (d : ℝ), 0 < d → d < m → ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 ≤ s ∧
      ∀ᶠ z : ℕ × ℕ in cutoffs, YangMillsThermalCurvature.curvature
        (σ w z) (b w z) ((C.period (o z.1)).val : ℝ) s τ ≤ ε * Real.exp (-s*d)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := YangMillsWilsonHeat.band_of_wilson_curvature P ho m ht hτ σ b hb K hc selected probes estimate
end

#print axioms YangMillsHausdorff.weak_of_moments
#print axioms YangMillsHausdorff.weak_iff_moments
#print axioms YangMillsPeriodicHeat.heat_nonneg
#print axioms YangMillsPeriodicHeat.backward_scalar
#print axioms YangMillsPeriodicHeat.backward_bound
#print axioms YangMillsPeriodicHeat.freeze_backward
#print axioms YangMillsDampedWindows.continuous_coordinate
#print axioms YangMillsDampedWindows.damped_le
#print axioms YangMillsDampedWindows.moment_encoded
#print axioms YangMillsDampedWindows.moment_encoded_of_nonnegative
#print axioms YangMillsDampedWindows.encoded_open_null
#print axioms YangMillsDampedWindows.window_bounds
#print axioms YangMillsDampedWindows.window_tendsto_iff
#print axioms YangMillsDampedWindows.open_null
#print axioms YangMillsDampedWindows.interior_subset
#print axioms YangMillsDampedWindows.null_iff_damped_windows
#print axioms YangMillsDampedWindows.wordEnergy_nonnegative
#print axioms YangMillsDampedWindows.band_iff_damped_windows
#print axioms YangMillsPhaseWindows.continuous_of_moments
#print axioms YangMillsPhaseWindows.average_test
#print axioms YangMillsPhaseWindows.phase_test_zero
#print axioms YangMillsPhaseWindows.phase_window_zero
#print axioms YangMillsThermalBridge.effective_moment
#print axioms YangMillsThermalBridge.weak_of_periodic_readings
#print axioms YangMillsThermalBridge.effective_window
#print axioms YangMillsThermalBridge.band_of_averaged_periodic_windows
#print axioms YangMillsThermalCurvature.forward_difference
#print axioms YangMillsThermalCurvature.window_lower
#print axioms YangMillsThermalCurvature.window_tendsto_of_curvature
#print axioms YangMillsWilsonHeat.bundle_limit
#print axioms YangMillsWilsonHeat.limit_of_approximating_probes
#print axioms YangMillsWilsonHeat.band_of_wilson_curvature
#print axioms YangMillsOrderedHeat.period_tendsto
#print axioms YangMillsOrderedHeat.probe_limit
#print axioms YangMillsOrderedHeat.probe_average
#print axioms YangMillsThermalMultiplicity.boltzmann_multiplicity
#print axioms YangMillsThermalMultiplicity.partition_bounds
#print axioms YangMillsThermalMultiplicity.fixed_atom
#print axioms YangMillsThermalMultiplicity.persistent_window
#print axioms YangMillsTransferOrder.lower_order_witness
#print axioms YangMillsTransferOrder.deleted_cross_indefinite
#print axioms YangMillsTransferOrder.pinched_upper
#print axioms YangMillsPeriodicTransfer.haar_assemble
#print axioms YangMillsPeriodicTransfer.spatial_plaquette
#print axioms YangMillsPeriodicTransfer.energy_time_slices
#print axioms YangMillsPeriodicTransfer.raw_time_product
#print axioms YangMillsPeriodicTransfer.raw_assemble
#print axioms YangMillsPeriodicTransfer.partition_eq
#print axioms YangMillsPeriodicTransfer.wilson_assemble
#print axioms YangMillsPeriodicTransfer.finiteMoment_ring
#print axioms YangMillsPeriodicTransfer.integrate_clocks
#print axioms YangMillsPeriodicTransfer.spatial_observable_ring
#print axioms YangMillsPeriodicTransfer.spatial_two_point
#print axioms YangMillsWilsonGram.entry_exp
#print axioms YangMillsWilsonGram.fixed_gram
#print axioms YangMillsWilsonGram.spatial_fixed_gram
#print axioms YangMillsWilsonGram.spatial_fixed_action
#print axioms YangMillsWilsonGram.integral_nonneg_of_sample
#print axioms YangMillsWilsonGram.wilson_quadratic_nonneg
#print axioms YangMillsTimeStencil.times_card
#print axioms YangMillsTimeStencil.token_local
#print axioms YangMillsTimeStencil.word_local
#print axioms YangMillsTimeStencil.outside_slabs
#print axioms YangMillsTimeStencil.gibbs_complex
#print axioms YangMillsTimeStencil.local_wilson
#print axioms YangMillsTimeStencil.finiteMoment_stencil
#print axioms YangMillsSpectralBarycenter.bounded_kernel
#print axioms YangMillsSpectralBarycenter.mixture_eq_of_charFun
#print axioms YangMillsSpectralBarycenter.observable_eq_of_charFun
#print axioms YangMillsSpectralBarycenter.window_mass_of_charFun
#print axioms YangMillsSpectralBarycenter.heat_of_charFun
#print axioms YangMillsSpectralBarycenter.encoded_moment_of_charFun
