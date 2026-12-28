import YangMillsNonvacuum
import YangMillsInteriorWindows
import YangMillsBoundaryInfluence
import YangMillsBoundaryHarnack
import YangMillsSmallBoundary
import YangMillsGroundForm
import YangMillsSpatialRow
import YangMillsSpatialOscillation
import YangMillsKineticHaar
import YangMillsKineticTensor
import YangMillsWellsLocal
import YangMillsTransferWells

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {C : WilsonFamily g}

example (T : Hierarchy C) (R : T.Reconstructed) (tr : T.TraceTest)
    (hw : YangMillsNonvacuum.TwoPointMultilinear T) :
    PositiveFiniteMassGap T.theory ↔ ∃ m : ℝ, 0 < m ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 :=
  YangMillsNonvacuum.gap_iff_empty_band T R tr hw

example (β : ℝ) (U V : Slice g l) :
    halfWeight β U * slabWeight C β U V * halfWeight β V =
    halfWeight β V * slabWeight C β V U * halfWeight β U :=
  YangMillsGroundForm.kernel_symmetric C β V U

example (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, ∃ U V : Slice g n, ∀ β : ℝ,
      halfWeight β U = 1 ∧ halfWeight β V = Real.exp (-(c*β*(n.val:ℝ)^3)) :=
  YangMillsSpatialOscillation.simple_halfWeight_oscillation hg

example (β : ℝ) (hb : 0 ≤ β) (U : Slice g l) (i j : SpatialEdge l) (hne : j ≠ i)
    (u v : g.image) : YangMillsBoundaryInfluence.connected C β (fun _ => 1) U i j u v = 0 :=
  YangMillsBoundaryInfluence.kinetic_connected_zero C hb U hne u v

example {ι : Type*} {F : Filter ι} [F.NeBot] (T : Hierarchy C) (R : T.Reconstructed)
    (m : ℝ) (ν : List (T.labels.carrier × YangMills.TestFunction) → ι → FiniteMeasure ℝ)
    (identified : ∀ w, Tendsto (ν w) F (𝓝 (YangMillsInteriorWindows.wordEnergy T w))) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
      ∀ w a b, 0 < a → a ≤ b → b < m →
        Tendsto (fun i => (ν w i : Measure ℝ) (Set.Icc a b)) F (𝓝 0) :=
  YangMillsInteriorWindows.band_iff_interior_windows T R m ν identified

example (r : WilsonRegularity C) :
    ∃ W : Set g.image, IsOpen W ∧ 1 ∈ W ∧ ∀ M : ℝ, 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ p (n : ℕ+) (J : Slice g n → ℝ),
        (∀ V, 0 ≤ J V) →
        (∀ S, Integrable (fun V => slabWeight C (C.beta N p) S V * J V) (boundaryHaar C n)) →
        (∀ S, 0 < YangMillsBoundaryHarnack.future C (C.beta N p) J S) →
        ∀ (U V : Slice g n) (i : SpatialEdge n) (x : g.image), x ∈ W →
          M*C.mesh N * YangMillsSmallBoundary.rowDensity C (C.beta N p) J U V ≤
            YangMillsSmallBoundary.rowDensity C (C.beta N p) J (Function.update U i (x*U i)) V :=
  YangMillsSmallBoundary.running_nearby_rows C r

end

#print axioms YangMillsInteriorWindows.null_iff_interior_windows
#print axioms YangMillsInteriorWindows.band_iff_interior_windows
#print axioms YangMillsBoundaryInfluence.single_response
#print axioms YangMillsBoundaryInfluence.double_response
#print axioms YangMillsBoundaryInfluence.connected_response
#print axioms YangMillsBoundaryInfluence.kinetic_connected_zero
#print axioms YangMillsBoundaryInfluence.ground_connected
#print axioms YangMillsBoundaryHarnack.temporal_diff
#print axioms YangMillsBoundaryHarnack.slab_compare
#print axioms YangMillsBoundaryHarnack.future_compare
#print axioms YangMillsBoundaryHarnack.ground_compare
#print axioms YangMillsBoundaryHarnack.normalized_compare
#print axioms YangMillsSmallBoundary.running_nearby_rows
#print axioms YangMillsGroundForm.temporalEnergy_reverse
#print axioms YangMillsGroundForm.slabWeight_symmetric
#print axioms YangMillsGroundForm.kernel_symmetric
#print axioms YangMillsGroundForm.ground_identity
#print axioms YangMillsSpatialOscillation.row_nonconstant
#print axioms YangMillsSpatialOscillation.continuous_row
#print axioms YangMillsSpatialOscillation.row_not_ae_constant
#print axioms YangMillsSpatialOscillation.ground_effective_weight_range
#print axioms YangMillsSpatialOscillation.simple_noncommuting
#print axioms YangMillsSpatialOscillation.curved_energy
#print axioms YangMillsSpatialOscillation.simple_halfWeight_oscillation
#print axioms YangMillsKineticHaar.haar_floor_l2
#print axioms YangMillsKineticHaar.convolution_mean
#print axioms YangMillsKineticHaar.link_mass_bounds
#print axioms YangMillsKineticHaar.wilson_centered_l2
#print axioms YangMillsKineticHaar.wilson_iterate_l2
#print axioms YangMillsKineticTensor.nonexpansive_of_centered
#print axioms YangMillsKineticTensor.centered_product_bound
#print axioms YangMillsKineticTensor.product_preserves_full_mean
#print axioms YangMillsKineticTensor.centered_power_bound
#print axioms YangMillsKineticTensor.wilson_tensor_sum
#print axioms YangMillsTransferWells.adjacent_noise
#print axioms YangMillsTransferWells.adjacent_normalized
#print axioms YangMillsTransferWells.eigenvalue_upper
#print axioms YangMillsTransferWells.relative_lower
#print axioms YangMillsTransferWells.distinct
#print axioms YangMillsTransferWells.noise_row
#print axioms YangMillsTransferWells.k_pos
#print axioms YangMillsTransferWells.row_upper
#print axioms YangMillsTransferWells.trial_pair
#print axioms YangMillsTransferWells.trial_energy
#print axioms YangMillsTransferWells.centered_trial
#print axioms YangMillsTransferWells.relative_bound_limit
