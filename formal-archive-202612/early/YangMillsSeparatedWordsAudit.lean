import YangMillsCollarRank
import YangMillsPacketEstimate
import YangMillsPacketLimit
import YangMillsWordGram
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsCollarRank.interval_of_band
#print axioms YangMillsCollarRank.gap_of_polynomial
#print axioms YangMillsCollarRank.gap_of_seed
#print axioms YangMillsCollarRank.gap_of_moment_zero
#print axioms YangMillsCollarRank.thermal_count
#print axioms YangMillsPacketEstimate.exterior
#print axioms YangMillsPacketEstimate.projected_superposition
#print axioms YangMillsPacketEstimate.purity_upper
#print axioms YangMillsPacketEstimate.swap_defect
#print axioms YangMillsPacketLimit.no_nonzero_heat_limit
#print axioms YangMillsWordGram.telescope
#print axioms YangMillsWordGram.error_form
#print axioms YangMillsWordGram.relative
