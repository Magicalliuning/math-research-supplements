import YangMillsConditionalTilt
import YangMillsFreeNeighbors
import YangMillsPlaquetteOscillation
import YangMillsOSComparison
import YangMillsOSGram
import YangMillsTransitionWitness
import YangMillsWilsonPairReading

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter YangMillsPhaseInfrared YangMillsOrderedHeat YangMillsOSRatio
open scoped Topology

example (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    4 * Real.exp m *
      (Real.exp m * (heat μ (n+1)-heat μ (n+2)) - (heat μ n-heat μ (n+1))) ≤
    (Real.exp m-1)^2 * μ.real {p | 0 < time p ∧ time p < m} :=
  YangMillsOSDefect.defect_le_weight μ m n

example (σ τ : FiniteMeasure ℝ) (b : ℝ) {m s L : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hL : s+2 ≤ L) :
    let C := fun t => b + YangMillsPeriodicHeat.heat σ t + YangMillsPeriodicHeat.heat τ (L-t)
    4*Real.exp m * (Real.exp m * (C (s+1)-C (s+2)) - (C s-C (s+1))) ≤
      (Real.exp m-1)^2 * (σ : Measure ℝ).real (Ioo 0 m) :=
  YangMillsOrientedDefect.oriented_window σ τ b hm hs hL

example {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {T : Hierarchy C}
    (P : T.Properties order) (A : ℕ → WilsonProbe C) (M : T.Character → Measure Spacetime)
    [∀ i, IsFiniteMeasure (M i)] (m : ℝ) (hc : ∀ n, Continuous fun i => heat (M i) n)
    (reads : ∀ n, (A n).limitReading T = ∫ i, heat (M i) n ∂T.phaseMeasure)
    (cmp : ∃ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ b in cutoffs, finiteDefect A order m n b ≤ ε) :
    ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs, Real.exp m ^ n *
      ((A n).finiteReading b.2 (order b.1) - (A (n+1)).finiteReading b.2 (order b.1)) ≤ B :=
  bound_of_cofinal_comparison P A M m hc reads cmp


example (r : ℝ) (hr : 1<r) :
    let x := (r+1)/(2*r)
    1/r < x ∧ x < 1 ∧ 4*r*((1-x)*(r*x-1)) = (r-1)^2 :=
  YangMillsOSDefect.scalar_sharp r hr

#print axioms YangMillsConditionalTilt.event_bound
#print axioms YangMillsConditionalTilt.vanishes
#print axioms YangMillsConditionalTilt.three_influences
#print axioms YangMillsFreeNeighbors.some_free_edge
#print axioms YangMillsFreeNeighbors.torus_tree
#print axioms YangMillsFreeNeighbors.wilson_tree
#print axioms YangMillsOSComparison.band_of_ratio
#print axioms YangMillsOSComparison.persistent_witness
#print axioms YangMillsOSDefect.scalar_window
#print axioms YangMillsOSDefect.scalar_sharp
#print axioms YangMillsOSDefect.defect_le_weight
#print axioms YangMillsOSDefect.defect_of_quadratic_weight
#print axioms YangMillsOSGram.integral_left
#print axioms YangMillsOSGram.paired_integral
#print axioms YangMillsOSGram.smeared_reading
#print axioms YangMillsOSLocalization.smear_tendsto
#print axioms YangMillsOSLocalization.zero_of_total_limits
#print axioms YangMillsOSLocalization.pullback_zero
#print axioms YangMillsOSLocalization.band_of_localized_wilson
#print axioms YangMillsOSRatio.convex_alternative
#print axioms YangMillsOSRatio.finite_alternative
#print axioms YangMillsOSRatio.bound_of_cofinal_comparison
#print axioms YangMillsOrientedDefect.backward_nonpos
#print axioms YangMillsOrientedDefect.forward_window
#print axioms YangMillsOrientedDefect.oriented_window
#print axioms YangMillsOrientedTransitions.summable_adj
#print axioms YangMillsOrientedTransitions.backward_eq_adjoint
#print axioms YangMillsOrientedTransitions.no_nonpositive_forward
#print axioms YangMillsOrientedTransitions.heat_spectrum
#print axioms YangMillsOrientedTransitions.oriented_trace
#print axioms YangMillsOrientedTransitions.adjoint_reflection
#print axioms YangMillsOrientedTransitions.combined_trace
#print axioms YangMillsOrientedTransitions.summable_major_of_rows_and_columns
#print axioms YangMillsOrientedTransitions.summable_major_of_bounded_operator
#print axioms YangMillsOrientedTransitions.partition_pos
#print axioms YangMillsOrientedTransitions.summable_thermal
#print axioms YangMillsOrientedTransitions.gibbs_operator_trace
#print axioms YangMillsOrientedTransitions.gibbs_operator_trace_complex
#print axioms YangMillsOrientedTransitions.coefficient_adjoint
#print axioms YangMillsOrientedTransitions.forward_atom_pos
#print axioms YangMillsOrientedTransitions.combined_atom_pos
#print axioms YangMillsOrientedTransitions.matrix_trace
#print axioms YangMillsPlaquetteOscillation.site_cost_eq
#print axioms YangMillsPlaquetteOscillation.face_eq_twice_normalized
#print axioms YangMillsPlaquetteOscillation.change_formula
#print axioms YangMillsPlaquetteOscillation.witnessed_oscillation
#print axioms YangMillsPlaquetteOscillation.exact_oscillation
#print axioms YangMillsPlaquetteOscillation.normalized_witness
#print axioms YangMillsPlaquetteOscillation.no_inverse_beta_bound
#print axioms YangMillsTransitionWitness.gibbs_window
#print axioms YangMillsWilsonPairReading.word_append
#print axioms YangMillsWilsonPairReading.reading_continuous
#print axioms YangMillsWilsonPairReading.reading_append
#print axioms YangMillsWilsonPairReading.smear_eq_reading
#print axioms YangMillsWilsonPairReading.pair_smear
#print axioms YangMillsWilsonPairReading.pair_smear_profiles
