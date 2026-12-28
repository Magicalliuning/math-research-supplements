import YangMillsOSComparison
import YangMillsOSGram
import YangMillsOSDefect

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter YangMillsPhaseInfrared YangMillsOrderedHeat YangMillsOSRatio
open scoped Topology

example (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    4 * Real.exp m *
      (Real.exp m * (heat μ (n+1)-heat μ (n+2)) - (heat μ n-heat μ (n+1))) ≤
    (Real.exp m-1)^2 * μ.real {p | 0 < time p ∧ time p < m} :=
  YangMillsOSDefect.defect_le_weight μ m n

example {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {T : Hierarchy C}
    (P : T.Properties order) (A : ℕ → WilsonProbe C) (M : T.Character → Measure Spacetime)
    [∀ i, IsFiniteMeasure (M i)] (m : ℝ) (hc : ∀ n, Continuous fun i => heat (M i) n)
    (reads : ∀ n, (A n).limitReading T = ∫ i, heat (M i) n ∂T.phaseMeasure)
    (cmp : ∃ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ b in cutoffs, finiteDefect A order m n b ≤ ε) :
    ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs, Real.exp m ^ n *
      ((A n).finiteReading b.2 (order b.1) - (A (n+1)).finiteReading b.2 (order b.1)) ≤ B :=
  bound_of_cofinal_comparison P A M m hc reads cmp

#print axioms YangMillsOSLocalization.smear_tendsto
#print axioms YangMillsOSLocalization.zero_of_total_limits
#print axioms YangMillsOSLocalization.pullback_zero
#print axioms YangMillsOSLocalization.band_of_localized_wilson
#print axioms YangMillsOSGram.integral_left
#print axioms YangMillsOSGram.paired_integral
#print axioms YangMillsOSGram.smeared_reading
#print axioms YangMillsOSRatio.convex_alternative
#print axioms YangMillsOSRatio.finite_alternative
#print axioms YangMillsOSRatio.bound_of_cofinal_comparison
#print axioms YangMillsOSComparison.band_of_ratio
#print axioms YangMillsOSComparison.persistent_witness
#print axioms YangMillsOSDefect.scalar_window
#print axioms YangMillsOSDefect.scalar_sharp
#print axioms YangMillsOSDefect.defect_le_weight
#print axioms YangMillsOSDefect.defect_of_quadratic_weight
