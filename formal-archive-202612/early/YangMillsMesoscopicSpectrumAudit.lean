import YangMillsBoxHolonomy
import YangMillsBoxPressure
import YangMillsCurlSymbol
import YangMillsDirichletBudget
import YangMillsEvenProbe
import YangMillsMaxwellWindow
import YangMillsNativePressureWindow
import YangMillsPhysicalWindowBound
import YangMillsPinnedColumn
import YangMillsTubeGeometry
import YangMillsWilsonBandScaling
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsBoxPressure.box_rank
#print axioms YangMillsBoxPressure.rank_density
#print axioms YangMillsBoxPressure.determinant_cancels
#print axioms YangMillsBoxPressure.energy_squeeze
#print axioms YangMillsBoxPressure.residual_budget
#print axioms YangMillsBoxPressure.energy_variance
#print axioms YangMillsDirichletBudget.deficiency
#print axioms YangMillsDirichletBudget.translate_average
#print axioms YangMillsDirichletBudget.six_means
#print axioms YangMillsDirichletBudget.renormalized
#print axioms YangMillsEvenProbe.quadratic_shift
#print axioms YangMillsEvenProbe.heat_plateau
#print axioms YangMillsMaxwellWindow.wick_energy
#print axioms YangMillsMaxwellWindow.reciprocal_root
#print axioms YangMillsMaxwellWindow.propagator_recurrence
#print axioms YangMillsMaxwellWindow.det_split
#print axioms YangMillsMaxwellWindow.moment_gap
#print axioms YangMillsMaxwellWindow.no_fixed_factor
#print axioms YangMillsNativePressureWindow.signed_chord
#print axioms YangMillsNativePressureWindow.pressure_window
#print axioms YangMillsPhysicalWindowBound.low_energy_mass
#print axioms YangMillsPhysicalWindowBound.paired_heat
#print axioms YangMillsPhysicalWindowBound.offdiagonal
#print axioms YangMillsPhysicalWindowBound.smear
#print axioms YangMillsPinnedColumn.cap_row
#print axioms YangMillsPinnedColumn.propagate
#print axioms YangMillsPinnedColumn.restore
#print axioms YangMillsPinnedColumn.witness_cost
#print axioms YangMillsTubeGeometry.time_face
#print axioms YangMillsTubeGeometry.spatial_face
#print axioms YangMillsTubeGeometry.mean_axis
#print axioms YangMillsTubeGeometry.adjacent_axes
#print axioms YangMillsTubeGeometry.cap_dot
#print axioms YangMillsWilsonBandScaling.laplace_seven
#print axioms YangMillsWilsonBandScaling.band_integral
#print axioms YangMillsWilsonBandScaling.tilted_limit
#print axioms YangMillsWilsonBandScaling.positive_band
#print axioms YangMillsWilsonBandScaling.scale_separation
#print axioms YangMillsCurlSymbol.fiber_kernel
#print axioms YangMillsCurlSymbol.fiber_rank
#print axioms YangMillsCurlSymbol.six_diagonals
#print axioms YangMillsBoxHolonomy.filling
#print axioms YangMillsBoxHolonomy.boundary_cost
#print axioms YangMillsBoxHolonomy.exponent_margins
