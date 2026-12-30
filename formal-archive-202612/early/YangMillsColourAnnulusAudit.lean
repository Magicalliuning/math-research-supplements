import YangMillsVelocityPlane
import YangMillsCentreExchange
import YangMillsColourPinning
import YangMillsFramePolynomial
import YangMillsHolonomyGram
import YangMillsHorizontalCurve
import YangMillsWallCode
import YangMillsWallModes
import YangMillsWallTilt
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsCentreExchange.opposite_cost
#print axioms YangMillsCentreExchange.replica_budget
#print axioms YangMillsCentreExchange.orbit_cancel
#print axioms YangMillsCentreExchange.path_budget
#print axioms YangMillsCentreExchange.reflected_error
#print axioms YangMillsColourPinning.anchored_block
#print axioms YangMillsColourPinning.loop_energy
#print axioms YangMillsColourPinning.spectral_floor
#print axioms YangMillsFramePolynomial.resolve
#print axioms YangMillsFramePolynomial.residual_unit
#print axioms YangMillsFramePolynomial.residual_decay
#print axioms YangMillsFramePolynomial.product_error
#print axioms YangMillsFramePolynomial.frame_triple
#print axioms YangMillsHolonomyGram.short_perpendicular
#print axioms YangMillsHolonomyGram.gram_determinant
#print axioms YangMillsHolonomyGram.wishart_shift
#print axioms YangMillsHolonomyGram.exclude_low
#print axioms YangMillsHorizontalCurve.action_increment
#print axioms YangMillsHorizontalCurve.coefficient_neg
#print axioms YangMillsWallCode.cell_variance
#print axioms YangMillsWallCode.cell_loss
#print axioms YangMillsWallCode.face_bits
#print axioms YangMillsWallCode.likelihood_ratio
#print axioms YangMillsWallModes.centered_density
#print axioms YangMillsWallModes.observed_band
#print axioms YangMillsWallModes.code_rayleigh
#print axioms YangMillsWallTilt.tilted_loss
#print axioms YangMillsWallTilt.coded_variance
#print axioms YangMillsWallTilt.mesh_scale
