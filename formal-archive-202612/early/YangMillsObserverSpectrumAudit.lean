import YangMillsFaithfulInfrared
import YangMillsTraceInfraredSlopes
import YangMillsTraceHeatPencil
import YangMillsHeatSign
import YangMillsBoostContinuity
import YangMillsBoostDensity
import YangMillsInteriorFilter
import YangMillsJointObserver
import YangMillsLocalHeatPencil
import YangMillsLocalSpectralSeed
import YangMillsObserverCollar
import YangMillsObserverGap
import YangMillsObserverPhase
import YangMillsThreeTimesGap
import YangMillsTiltStencil
import YangMillsTraceCompensation
import YangMillsNonvacuum
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsBoostContinuity.finite_edge
#print axioms YangMillsBoostContinuity.continuous_density
#print axioms YangMillsBoostDensity.open_cell
#print axioms YangMillsBoostDensity.strip
#print axioms YangMillsBoostDensity.cap
#print axioms YangMillsBoostDensity.interior_positive
#print axioms YangMillsInteriorFilter.unit_peak
#print axioms YangMillsInteriorFilter.stable
#print axioms YangMillsInteriorFilter.stable_powers
#print axioms YangMillsInteriorFilter.center_floor
#print axioms YangMillsInteriorFilter.square_readout
#print axioms YangMillsJointObserver.bound
#print axioms YangMillsJointObserver.finite_boundary
#print axioms YangMillsJointObserver.continuous_observe
#print axioms YangMillsLocalHeatPencil.three_times
#print axioms YangMillsLocalHeatPencil.negative_iff
#print axioms YangMillsLocalHeatPencil.local_uniqueness
#print axioms YangMillsLocalHeatPencil.finite_strict
#print axioms YangMillsLocalHeatPencil.strict_reading
#print axioms YangMillsLocalSpectralSeed.null_iff
#print axioms YangMillsLocalSpectralSeed.finite_seed
#print axioms YangMillsObserverCollar.positive
#print axioms YangMillsObserverCollar.strip
#print axioms YangMillsObserverGap.collar_open
#print axioms YangMillsObserverGap.band_iff_collar
#print axioms YangMillsObserverGap.band_of_density_zero
#print axioms YangMillsObserverPhase.band_of_mixed_zeros
#print axioms YangMillsThreeTimesGap.gap_iff_three_heats
#print axioms YangMillsTiltStencil.partial_limit
#print axioms YangMillsTiltStencil.term_cap
#print axioms YangMillsTiltStencil.tail_cap
#print axioms YangMillsTiltStencil.damped_tail
#print axioms YangMillsTiltStencil.damped_contract
#print axioms YangMillsTraceCompensation.repair
#print axioms YangMillsTraceCompensation.slowest_coefficient
#print axioms YangMillsHeatSign.single_crossing
#print axioms YangMillsHeatSign.nonnegative_moment
#print axioms YangMillsHeatSign.heat_crossing
#print axioms YangMillsTraceHeatPencil.scaled
#print axioms YangMillsTraceHeatPencil.actual_trace_ratio
#print axioms YangMillsTraceInfraredSlopes.filtered_limit
#print axioms YangMillsTraceInfraredSlopes.often_strict
#print axioms YangMillsFaithfulInfrared.weighted_window
