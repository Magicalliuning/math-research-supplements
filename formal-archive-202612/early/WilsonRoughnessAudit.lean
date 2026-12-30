import YangMillsRegionSelection
import YangMillsBareSkeleton
import YangMillsSharedTransport
import YangMillsNeutralResponse
import YangMillsConditionalTests

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

example {g : GaugeGroup} (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 1 ≤ β)
      (R : Finset (Face l)),
      (∫ U, if ∑ p ∈ R, cost U p ≤ c*R.card/β then (1:ℝ) else 0 ∂wilsonLaw g l β C.haar) ≤
      Real.exp (-(Real.log 2/6)*(R.card:ℝ)) := YangMillsRegionSelection.region_lower_tail hg

example {g : GaugeGroup} (hg : g.IsSimple) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val)
      (U : Configuration g l) (p : Face l) (β : ℝ) (_ : 1 ≤ β) (a : g.image),
      let e : Edge l := (p.1,p.2.val.1)
      (∫ z in {z | YangMillsMatrixBalls.chord
        (plaquette (Function.update U e z) p.1 p.2.val.1 p.2.val.2) a ≤ η/Real.sqrt β},
        YangMillsCycle.conditional C U e β z ∂C.haar) ≤ 1/8 := YangMillsWilsonSmallBall.plaquette_ball hg

example (α γ z : ℝ) :
    HasDerivAt (fun s => YangMillsNeutralResponse.reading s (Real.cos (α-γ)) (Real.cos (α+γ)) z)
      (8*Real.sin α*Real.sin γ*z*(1-z)) 0 := YangMillsNeutralResponse.reading_derivative α γ z

#print axioms YangMillsBareSkeleton.component_displacement
#print axioms YangMillsBareSkeleton.uniform_orbit
#print axioms YangMillsBareSkeleton.product_bound
#print axioms YangMillsBareSkeleton.polynomial_weight_vanishes
#print axioms YangMillsConditionalTests.density_square
#print axioms YangMillsConditionalTests.centered_test
#print axioms YangMillsHaarPacking.paired_packing
#print axioms YangMillsHaarPacking.tilt_split
#print axioms YangMillsHaarPacking.low_cost_tail
#print axioms YangMillsMatrixBalls.chord_penalty
#print axioms YangMillsMatrixBalls.chord_left
#print axioms YangMillsMatrixBalls.chord_right
#print axioms YangMillsMatrixBalls.chord_inv
#print axioms YangMillsMatrixBalls.chord_triangle
#print axioms YangMillsMatrixBalls.radial_interval
#print axioms YangMillsNeutralResponse.reading_derivative
#print axioms YangMillsNeutralResponse.polynomial_reading
#print axioms YangMillsNeutralResponse.polynomial_bounded
#print axioms YangMillsNeutralResponse.uniform_moment
#print axioms YangMillsNeutralResponse.haar_axis_response
#print axioms YangMillsNeutralResponse.covariance_error
#print axioms YangMillsPairedShift.penalty_pair
#print axioms YangMillsPairedShift.staple_pair
#print axioms YangMillsPairedShift.pair_weight
#print axioms YangMillsRegionSelection.select_faces
#print axioms YangMillsRegionSelection.region_lower_tail
#print axioms YangMillsRegionalCurvature.regional_moment
#print axioms YangMillsRegionalCurvature.regional_tail
#print axioms YangMillsSharedTransport.shared_sum
#print axioms YangMillsSharedTransport.frame_gram
#print axioms YangMillsSharedTransport.axis_reading
#print axioms YangMillsSharedTransport.mixing_difference
#print axioms YangMillsSharedTransport.response_lower
#print axioms YangMillsSharedTransport.mean_response
#print axioms YangMillsWilsonPeeling.transfer
#print axioms YangMillsWilsonPeeling.peel
#print axioms YangMillsWilsonPeeling.product_estimate
#print axioms YangMillsWilsonPivot.action_pair
#print axioms YangMillsWilsonPivot.conditional_packing
#print axioms YangMillsWilsonSmallBall.uniform_link_ball
#print axioms YangMillsWilsonSmallBall.plaquette_ball
