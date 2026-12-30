import YangMillsEuclideanReplicas
import YangMillsMixedPackets
import YangMillsMomentumBin
import YangMillsMovingWindow
import YangMillsPairCalibration
import YangMillsPairLimit
import YangMillsPairPatch
import YangMillsPhysicalTilt
import YangMillsRestRotation
import YangMillsTraceReturn
import YangMillsTwoBodyDensity
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsEuclideanReplicas.bin_collision
#print axioms YangMillsEuclideanReplicas.coherent_bin
#print axioms YangMillsEuclideanReplicas.bernstein_cost
#print axioms YangMillsEuclideanReplicas.damped_shell
#print axioms YangMillsEuclideanReplicas.tilted_sum
#print axioms YangMillsEuclideanReplicas.scaled_tail
#print axioms YangMillsEuclideanReplicas.coefficient_resolution
#print axioms YangMillsMixedPackets.mixed_liminf_pos
#print axioms YangMillsMixedPackets.selected_gap_of_mixture
#print axioms YangMillsMomentumBin.energy_lipschitz
#print axioms YangMillsMomentumBin.bin_lower
#print axioms YangMillsMomentumBin.cusp
#print axioms YangMillsMovingWindow.scaled_weight
#print axioms YangMillsMovingWindow.separation_budget
#print axioms YangMillsMovingWindow.persistent_packet
#print axioms YangMillsMovingWindow.gap_of_finite_readings
#print axioms YangMillsPairCalibration.boost_minor_det
#print axioms YangMillsPairCalibration.boost_minor_nonzero
#print axioms YangMillsPairCalibration.rest_jacobian
#print axioms YangMillsPairCalibration.uv_constant
#print axioms YangMillsPairLimit.weak_of_cluster
#print axioms YangMillsPairLimit.gap_of_packet_limits
#print axioms YangMillsPairPatch.packet_lower
#print axioms YangMillsPairPatch.add_in_support
#print axioms YangMillsPhysicalTilt.lower_tail
#print axioms YangMillsPhysicalTilt.normalized_heat
#print axioms YangMillsPhysicalTilt.dyadic_budget
#print axioms YangMillsRestRotation.opposite
#print axioms YangMillsRestRotation.gap_of_rest_hole
#print axioms YangMillsTraceReturn.slice_mass
#print axioms YangMillsTraceReturn.finite_return
#print axioms YangMillsTraceReturn.leakage_ratio
#print axioms YangMillsTraceReturn.scaled_vanish
#print axioms YangMillsTwoBodyDensity.factor_pos
#print axioms YangMillsTwoBodyDensity.factor_bounds
#print axioms YangMillsTwoBodyDensity.density_zero_iff
