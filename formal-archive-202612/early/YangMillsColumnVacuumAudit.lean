import YangMillsColumnPinning
import YangMillsColumnThreshold
import YangMillsColumnVariance
import YangMillsHeatbathGraph
import YangMillsPlaquetteStar
import YangMillsPrivateRefresh
import YangMillsSlabCollar
import YangMillsSliceMoments
import YangMillsSlicePrediction
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsColumnPinning.cost_separation
#print axioms YangMillsColumnPinning.cap_budget
#print axioms YangMillsColumnThreshold.packet_vanishes
#print axioms YangMillsColumnThreshold.band_from_columns
#print axioms YangMillsColumnVariance.mean_square
#print axioms YangMillsColumnVariance.relative_variance
#print axioms YangMillsColumnVariance.outer_weight
#print axioms YangMillsColumnVariance.slab_residual
#print axioms YangMillsHeatbathGraph.cross_update
#print axioms YangMillsHeatbathGraph.tensor_defect
#print axioms YangMillsHeatbathGraph.plaquette_fraction
#print axioms YangMillsHeatbathGraph.dictionary_test
#print axioms YangMillsPlaquetteStar.star_floor
#print axioms YangMillsPlaquetteStar.boundary_count
#print axioms YangMillsPlaquetteStar.exceptional_count
#print axioms YangMillsPrivateRefresh.orthogonal_cost
#print axioms YangMillsPrivateRefresh.stable_cost
#print axioms YangMillsSlabCollar.right_collar
#print axioms YangMillsSlabCollar.two_arcs
#print axioms YangMillsSlabCollar.joint_marginals
#print axioms YangMillsSliceMoments.supported_loss
#print axioms YangMillsSliceMoments.hidden_reading
#print axioms YangMillsSlicePrediction.prediction_square
#print axioms YangMillsSlicePrediction.optimal_prediction
#print axioms YangMillsSlicePrediction.physical_price
#print axioms YangMillsSlicePrediction.threshold
