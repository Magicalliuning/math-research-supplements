import YangMillsEndpointTwist
import YangMillsGaussianForce
import YangMillsMeanPlaquette
import YangMillsOddSpectrum
import YangMillsPeriodicForce
import YangMillsSlabColor
import YangMillsSlabCurvature
import YangMillsSlabGaugeKernel
import YangMillsSlabScore
import YangMillsSlabSusceptibility
import YangMillsStapleInfluence
import YangMillsThermalInfluence
import YangMillsNonvacuum
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
#check (show (∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧
  ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)
  from OMA.S_wpc_yang_mills_existence_and_mass_gap.main)

#print axioms YangMillsEndpointTwist.parallel_faces
#print axioms YangMillsEndpointTwist.temporal_faces
#print axioms YangMillsEndpointTwist.lower_parabola
#print axioms YangMillsGaussianForce.face_second
#print axioms YangMillsGaussianForce.face_first
#print axioms YangMillsGaussianForce.curvature_defect
#print axioms YangMillsGaussianForce.stein_bound
#print axioms YangMillsMeanPlaquette.pressure_difference
#print axioms YangMillsMeanPlaquette.per_face
#print axioms YangMillsMeanPlaquette.isolated
#print axioms YangMillsOddSpectrum.signed_circle
#print axioms YangMillsOddSpectrum.symbol_bounds
#print axioms YangMillsOddSpectrum.propagator
#print axioms YangMillsOddSpectrum.shell_weight
#print axioms YangMillsOddSpectrum.subthreshold
#print axioms YangMillsPeriodicForce.odd_reflection
#print axioms YangMillsPeriodicForce.odd_gauge
#print axioms YangMillsPeriodicForce.skew_term
#print axioms YangMillsPeriodicForce.half_pair
#print axioms YangMillsPeriodicForce.face_total
#print axioms YangMillsPeriodicForce.odd_contact
#print axioms YangMillsPeriodicForce.susceptibility
#print axioms YangMillsPeriodicForce.tilted_variance
#print axioms YangMillsPeriodicForce.untilt
#print axioms YangMillsSlabColor.next_color
#print axioms YangMillsSlabColor.separated_slots
#print axioms YangMillsSlabColor.pivots_per_block
#print axioms YangMillsSlabCurvature.multiply
#print axioms YangMillsSlabCurvature.four_square
#print axioms YangMillsSlabCurvature.slice_constant
#print axioms YangMillsSlabGaugeKernel.mixed_as_endpoint
#print axioms YangMillsSlabGaugeKernel.twist_kernel
#print axioms YangMillsSlabGaugeKernel.physical_average
#print axioms YangMillsSlabGaugeKernel.gauge_composition
#print axioms YangMillsSlabGaugeKernel.transported_mixed
#print axioms YangMillsSlabScore.exponential_bound
#print axioms YangMillsSlabScore.two_arm
#print axioms YangMillsSlabScore.cs
#print axioms YangMillsSlabScore.arc
#print axioms YangMillsSlabSusceptibility.shift
#print axioms YangMillsSlabSusceptibility.telescope
#print axioms YangMillsSlabSusceptibility.energy_budget
#print axioms YangMillsSlabSusceptibility.response_cap
#print axioms YangMillsStapleInfluence.hemisphere
#print axioms YangMillsStapleInfluence.wrong_sign
#print axioms YangMillsStapleInfluence.tv_witness
#print axioms YangMillsStapleInfluence.radial_cost
#print axioms YangMillsStapleInfluence.near_flat_tv
#print axioms YangMillsStapleInfluence.accepted_ball
#print axioms YangMillsThermalInfluence.spherical_band
#print axioms YangMillsThermalInfluence.average_row
