import YangMillsNullPolarization
import YangMillsSpatialCharge
import YangMillsStressAtom
import YangMillsStressLittleGroup
import YangMillsStressShell
import YangMillsTraceEnergy
import YangMillsTraceHeat
import YangMillsNonvacuum
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsNullPolarization.shear_rigidity
#print axioms YangMillsNullPolarization.only_null_square
#print axioms YangMillsSpatialCharge.ratio_cap
#print axioms YangMillsSpatialCharge.massive_ratio
#print axioms YangMillsSpatialCharge.charge_limit
#print axioms YangMillsStressAtom.continuous_cdf
#print axioms YangMillsStressAtom.below_mass
#print axioms YangMillsStressAtom.atom_reading
#print axioms YangMillsStressLittleGroup.null_isometries
#print axioms YangMillsStressLittleGroup.null_trace
#print axioms YangMillsStressLittleGroup.rest_diagonal
#print axioms YangMillsStressLittleGroup.boosted_entry
#print axioms YangMillsStressLittleGroup.gram_bound
#print axioms YangMillsStressShell.radius_cap
#print axioms YangMillsStressShell.shell_sixth
#print axioms YangMillsStressShell.longitudinal_cap
#print axioms YangMillsStressShell.massless_weight
#print axioms YangMillsTraceEnergy.measurable_window
#print axioms YangMillsTraceEnergy.moment_window
#print axioms YangMillsTraceEnergy.projection_norm
#print axioms YangMillsTraceEnergy.trace_window
#print axioms YangMillsTraceEnergy.nonempty_of_soft_coefficient
#print axioms YangMillsTraceHeat.kernel_cap
#print axioms YangMillsTraceHeat.kernel_limit
#print axioms YangMillsTraceHeat.heat_of_inverse_moment
