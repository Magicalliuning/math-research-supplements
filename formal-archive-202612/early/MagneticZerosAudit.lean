import YangMillsNativeReflection
import YangMillsCylinderBudget
import YangMillsMarkedCumulant
import YangMillsTemporalCuts
import YangMillsKineticBuffer
import YangMillsPlaquetteHop
import YangMillsSpatialVariance
import YangMillsRealCrossover
import YangMillsMagneticSusceptibility

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory Metric Set Filter YangMillsWilsonLink YangMillsStarCover
open YangMillsMagneticPath YangMillsMagneticSusceptibility YangMillsNativeReflection
open scoped Topology

example : timeAxis = Fin.last 3 := rfl

example {g : GaugeGroup} {l : ℕ+} (hl : 2 ∣ l.val) (U : Configuration g l) :
    retained hl (reflect (Fin.last 3) U) = reflectRetained (Fin.last 3) hl (retained hl U) :=
  reflection_equivariant timeAxis hl U

example {g : GaugeGroup} {l : ℕ+} (C : WilsonFamily g) (β : ℝ) (F : Configuration g l → ℂ) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) = readAt C β β F := (physical_reading C β F).symm

example {g : GaugeGroup} (l : ℕ+) (C : WilsonFamily g) (β : ℝ) :
    (kinetic C l β).tilted (fun U => -β*magnetic U) = wilsonLaw g l β C.haar := diagonal_law C l β

example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (hS : Measurable S) {B r R : ℝ} (hb : 0 < B) (hr : 0 < r) (h : r < R)
    (bounded : ∀ x, |S x| ≤ B) (mean : ∫ x, S x ∂μ = 0) (v : 4*B/r < ∫ x, (S x)^2 ∂μ) :
    ∃ w ∈ ball (0:ℂ) R, complexMGF S μ w = 0 :=
  YangMillsBoundedPartition.susceptibility_zero μ S hS hb hr h bounded mean v

example {a b : ℝ} (ha : 0 ≤ a) (haa : a < 1) (hb : 0 ≤ b) (hbb : b ≤ 1) :
    HasSum (fun n : ℕ => a^(2*(n+1))*YangMillsPlaquetteHop.overlapVariance a b (n+1)/16)
      (YangMillsPlaquetteHop.hop a b) := YangMillsPlaquetteHop.sum_hop ha haa hb hbb

example (n k : ℕ) (h : Fin (k+1) → ℕ) (covers : n ≤ ∑ j, h j) :
    ∃ j, n ≤ (k+1)*h j := YangMillsKineticBuffer.empty_arc h covers

example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (mS : Measurable S) {z a b : ℝ} (hz : 0 ≤ z)
    (h : Real.exp b ≤ ∫ x, Real.exp (z*S x) ∂μ) :
    (∫ x in {x | S x ≤ a}, Real.exp (z*S x) ∂μ) / (∫ x, Real.exp (z*S x) ∂μ) ≤
      Real.exp (z*a-b) := YangMillsRealTilt.lower_tail μ S mS hz h
#print axioms YangMillsBoundedPartition.susceptibility_zero
#print axioms YangMillsCylinderBudget.column_le_block
#print axioms YangMillsCylinderBudget.inverse_terminal
#print axioms YangMillsCylinderBudget.source_norm
#print axioms YangMillsFisherDisk.log_susceptibility
#print axioms YangMillsFisherZero.exists_zero
#print axioms YangMillsKineticBuffer.spectral_buffer
#print axioms YangMillsKineticBuffer.product_buffer
#print axioms YangMillsKineticBuffer.empty_arc
#print axioms YangMillsKineticBuffer.exponent_budget
#print axioms YangMillsMagneticPath.electric_faces
#print axioms YangMillsMagneticPath.magnetic_cont
#print axioms YangMillsMagneticPath.physical_reading
#print axioms YangMillsMagneticPath.response_at
#print axioms YangMillsMagneticSusceptibility.kinetic_probability
#print axioms YangMillsMagneticSusceptibility.diagonal_law
#print axioms YangMillsMagneticSusceptibility.kinetic_zero
#print axioms YangMillsMarkedCumulant.joint_lipschitz
#print axioms YangMillsNativeReflection.parity_site
#print axioms YangMillsNativeReflection.reflection_chosen
#print axioms YangMillsNativeReflection.reflection_equivariant
#print axioms YangMillsNativeReflection.pairing_preserved
#print axioms YangMillsNativeReflection.native_time_pairing
#print axioms YangMillsPlaquetteHop.sum_hop
#print axioms YangMillsPlaquetteHop.rescale_id
#print axioms YangMillsPlaquetteHop.scaling_limit
#print axioms YangMillsRealTilt.survival
#print axioms YangMillsRealTilt.lower_tail
#print axioms YangMillsSpatialVariance.row_sum
#print axioms YangMillsSpatialVariance.total_second
#print axioms YangMillsTemporalCuts.pair_error
#print axioms YangMillsTemporalCuts.normalize_error
#print axioms YangMillsTemporalCuts.ring_moment
#print axioms YangMillsRealCrossover.tilted_rayleigh
#print axioms YangMillsRealCrossover.crosses
