import YangMillsThermalCuts
import YangMillsAlternatingCuts
import YangMillsBasisDetection
import YangMillsClockReadings
import YangMillsClockSmear
import YangMillsElectricDegrees
import YangMillsElectricEnvelope
import YangMillsEndpointWeights
import YangMillsRadialClock
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsAlternatingCuts.two_cuts
#print axioms YangMillsAlternatingCuts.physical_readout
#print axioms YangMillsAlternatingCuts.heat_quotient
#print axioms YangMillsBasisDetection.letters_countable
#print axioms YangMillsBasisDetection.word_span
#print axioms YangMillsBasisDetection.projection_iff
#print axioms YangMillsClockReadings.signed_reading
#print axioms YangMillsClockReadings.choose_tolerance
#print axioms YangMillsClockReadings.same_hierarchy
#print axioms YangMillsClockSmear.complex_reading
#print axioms YangMillsClockSmear.smear_error
#print axioms YangMillsElectricDegrees.tilted_tail
#print axioms YangMillsElectricDegrees.poisson_price
#print axioms YangMillsElectricDegrees.clock_range
#print axioms YangMillsElectricEnvelope.heat_spectral_majorant
#print axioms YangMillsElectricEnvelope.spectral_tail
#print axioms YangMillsElectricEnvelope.choose_clock
#print axioms YangMillsElectricEnvelope.joint_density
#print axioms YangMillsElectricEnvelope.joint_bins
#print axioms YangMillsEndpointWeights.marked_edge
#print axioms YangMillsEndpointWeights.endpoint_shift
#print axioms YangMillsEndpointWeights.prepared_tail
#print axioms YangMillsRadialClock.gaussian_weight
#print axioms YangMillsRadialClock.bridge_radius
#print axioms YangMillsRadialClock.clock_floor
#print axioms YangMillsRadialClock.radius_threshold
#print axioms YangMillsThermalCuts.partition_loss
#print axioms YangMillsThermalCuts.half_overlap
