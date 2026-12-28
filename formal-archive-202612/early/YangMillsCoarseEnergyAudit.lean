import YangMillsCoarseBands
import YangMillsDensityShift
import YangMillsHaarFusion
import YangMillsLinkAffinity
import YangMillsNeutralBand
import YangMillsOrbitVariance
import YangMillsPhaseBounds
import YangMillsPivotColors
import YangMillsPlaquettePhase
import YangMillsShortRoot
import YangMillsNonvacuum
import YangMillsWilsonTransfer
import YangMillsHardTransfer
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsCoarseBands.two_bands
#print axioms YangMillsCoarseBands.vacuum_subtraction
#print axioms YangMillsCoarseBands.delete_bare
#print axioms YangMillsCoarseBands.energy_window
#print axioms YangMillsDensityShift.integral_tv
#print axioms YangMillsDensityShift.wilson_shift
#print axioms YangMillsDensityShift.finite_type
#print axioms YangMillsHaarFusion.schur_sum
#print axioms YangMillsHaarFusion.shared_character
#print axioms YangMillsLinkAffinity.right_action_pair
#print axioms YangMillsLinkAffinity.midpoint_affinity
#print axioms YangMillsLinkAffinity.integrated_affinity
#print axioms YangMillsLinkAffinity.affinity_variance
#print axioms YangMillsNeutralBand.positive_middle
#print axioms YangMillsNeutralBand.half_step_bound
#print axioms YangMillsNeutralBand.excited_weight
#print axioms YangMillsOrbitVariance.spread_from_affinity
#print axioms YangMillsOrbitVariance.wilson_orbit
#print axioms YangMillsPhaseBounds.tilted_chord
#print axioms YangMillsPhaseBounds.peak_from_interval
#print axioms YangMillsPivotColors.face_sparse
#print axioms YangMillsPivotColors.run_hits
#print axioms YangMillsPivotColors.three_runs
#print axioms YangMillsPlaquettePhase.cosh_shrink
#print axioms YangMillsPlaquettePhase.latitude_chord
#print axioms YangMillsPlaquettePhase.grid_variation
#print axioms YangMillsPlaquettePhase.fold_density
#print axioms YangMillsPlaquettePhase.difference_readout
#print axioms YangMillsShortRoot.power_displacement
#print axioms YangMillsShortRoot.root_contraction
#print axioms YangMillsNonvacuum.gap_iff_empty_band
#print axioms YangMillsWilsonTransfer.wilson_spatial_transfer
#print axioms YangMillsHardTransfer.low_energy_projection
#print axioms YangMillsWilsonPivot.action_pair
#print axioms YangMillsBareSkeleton.component_displacement
