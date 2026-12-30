import YangMillsElectricSeam
import YangMillsElectricWeyl
import YangMillsElectricWindow
import YangMillsGraphCompression
import YangMillsGraphFieldCost
import YangMillsLocalGraph
import YangMillsPeriodicSlab
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsElectricSeam.seam_cost
#print axioms YangMillsElectricSeam.weighted_twist
#print axioms YangMillsElectricSeam.seam_variance
#print axioms YangMillsElectricSeam.adjacent_kernel
#print axioms YangMillsElectricWeyl.weyl_rescale
#print axioms YangMillsElectricWeyl.uniform_inverse
#print axioms YangMillsElectricWeyl.radial_polynomial
#print axioms YangMillsElectricWeyl.kernel_L1
#print axioms YangMillsElectricWindow.relative_form
#print axioms YangMillsElectricWindow.leading_form
#print axioms YangMillsElectricWindow.to_relative
#print axioms YangMillsElectricWindow.vanishes_at_late_times
#print axioms YangMillsGraphCompression.relative_integral
#print axioms YangMillsGraphCompression.chart_quadratic_error
#print axioms YangMillsGraphCompression.higher_chaos_bound
#print axioms YangMillsGraphCompression.moving_test_limit
#print axioms YangMillsGraphFieldCost.projected_sum
#print axioms YangMillsGraphFieldCost.cost_diverges
#print axioms YangMillsGraphFieldCost.field_cost_diverges
#print axioms YangMillsLocalGraph.score_budget
#print axioms YangMillsLocalGraph.density_from_averages
#print axioms YangMillsLocalGraph.density_uniform
#print axioms YangMillsLocalGraph.split_norm
#print axioms YangMillsPeriodicSlab.exponential_chord
#print axioms YangMillsPeriodicSlab.trace_chord
