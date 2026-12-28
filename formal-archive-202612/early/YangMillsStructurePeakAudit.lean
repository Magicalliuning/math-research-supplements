import YangMillsBondPeak
import YangMillsDirichletTrial
import YangMillsFejerPacket
import YangMillsMomentumGram
import YangMillsPhysicalTubes
import YangMillsVelocityPlane
import YangMillsWallMoments
import YangMillsWallScale
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsBondPeak.geometric_identity
#print axioms YangMillsBondPeak.real_weight
#print axioms YangMillsBondPeak.denom_pos
#print axioms YangMillsBondPeak.component_mono
#print axioms YangMillsBondPeak.reflected_peak
#print axioms YangMillsDirichletTrial.diagonal_loss
#print axioms YangMillsDirichletTrial.trial_error
#print axioms YangMillsFejerPacket.packet_cost
#print axioms YangMillsFejerPacket.cell_floor
#print axioms YangMillsFejerPacket.cell_mass
#print axioms YangMillsFejerPacket.backwards_count
#print axioms YangMillsFejerPacket.two_small_axes
#print axioms YangMillsMomentumGram.gram_trace
#print axioms YangMillsMomentumGram.coercivity_of_peak
#print axioms YangMillsMomentumGram.peak_of_coercivity
#print axioms YangMillsMomentumGram.heavy_trace
#print axioms YangMillsMomentumGram.bad_parameter_measure
#print axioms YangMillsPhysicalTubes.jacobian_floor
#print axioms YangMillsPhysicalTubes.shell_tube
#print axioms YangMillsPhysicalTubes.shells_plus_core
#print axioms YangMillsPhysicalTubes.massless_lower
#print axioms YangMillsVelocityPlane.subluminal_plane
#print axioms YangMillsVelocityPlane.spatial_zero_plane
#print axioms YangMillsVelocityPlane.band_away_from_plane
#print axioms YangMillsWallMoments.cutoff_budget
#print axioms YangMillsWallMoments.squared_deficit
#print axioms YangMillsWallMoments.eighth_power
#print axioms YangMillsWallMoments.covariance_replacement
#print axioms YangMillsWallMoments.near_far_sum
#print axioms YangMillsWallScale.scale_test
#print axioms YangMillsWallScale.annular_iteration
#print axioms YangMillsWallScale.low_window
#print axioms YangMillsWallScale.annular_loss
#print axioms YangMillsWallScale.controlled_annulus
