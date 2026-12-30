import YangMillsColumnSwap
import YangMillsGoodFiber
import YangMillsHaarCenter
import YangMillsHoleGeometry
import YangMillsMovingCut
import YangMillsPairedCut
import YangMillsTemporalMark
import YangMillsWallReflection
import YangMillsNonvacuum
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsColumnSwap.matching_integral
#print axioms YangMillsColumnSwap.free_floor
#print axioms YangMillsColumnSwap.split_free
#print axioms YangMillsColumnSwap.no_mark
#print axioms YangMillsColumnSwap.segment_weight
#print axioms YangMillsColumnSwap.swap_zero
#print axioms YangMillsColumnSwap.event_error
#print axioms YangMillsGoodFiber.least_squares
#print axioms YangMillsGoodFiber.regression
#print axioms YangMillsGoodFiber.restricted_floor
#print axioms YangMillsHaarCenter.centered
#print axioms YangMillsHaarCenter.actual_floor
#print axioms YangMillsHoleGeometry.chord_symm
#print axioms YangMillsHoleGeometry.gauge_step
#print axioms YangMillsHoleGeometry.move_square
#print axioms YangMillsHoleGeometry.path_moves
#print axioms YangMillsHoleGeometry.mixed_tube
#print axioms YangMillsHoleGeometry.tube_weight
#print axioms YangMillsMovingCut.sum_innovations
#print axioms YangMillsMovingCut.cut_reading
#print axioms YangMillsMovingCut.cut_average
#print axioms YangMillsMovingCut.fixed_cut_bad
#print axioms YangMillsPairedCut.align_left
#print axioms YangMillsPairedCut.align_right
#print axioms YangMillsPairedCut.align_pair_preserves
#print axioms YangMillsPairedCut.open_arcs
#print axioms YangMillsPairedCut.pair_floor
#print axioms YangMillsPairedCut.source_tail
#print axioms YangMillsTemporalMark.half_square
#print axioms YangMillsTemporalMark.Schur_floor
#print axioms YangMillsTemporalMark.one_gram
#print axioms YangMillsTemporalMark.slice_floor
#print axioms YangMillsTemporalMark.symmetric_mark
#print axioms YangMillsWallReflection.residual_reading
#print axioms YangMillsWallReflection.os_bound
