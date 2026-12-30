import YangMillsWilsonTransfer

namespace YangMillsSlabGaugeKernel
open MeasureTheory
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def bare (β : ℝ) (U V : Slice g l) :=
  halfWeight β U * Real.exp (-β * temporalEnergy U V 1) * halfWeight β V

theorem mixed_as_endpoint (U V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) :
    mixed U V τ e = mixed U (gauge τ V) 1 e := by
  simp [mixed, YangMillsWilsonTransfer.gauge, mul_assoc]

theorem twist_kernel (β : ℝ) (U V : Slice g l) (τ : Temporal g l) :
    bare β U (gauge τ V) =
      halfWeight β U * Real.exp (-β * temporalEnergy U V τ) * halfWeight β V := by
  unfold bare
  rw [halfWeight_gauge β τ V]
  have eqn : temporalEnergy U (gauge τ V) 1 = temporalEnergy U V τ := by
    unfold temporalEnergy
    apply Finset.sum_congr rfl
    intro e _
    rw [← mixed_as_endpoint U V τ e]
  rw [eqn]

/-- The true one-slab physical kernel is the Haar average of the bare
temporal-gauge kernel on its upper endpoint. -/
theorem physical_average (C : WilsonFamily g) (β : ℝ) (U V : Slice g l) :
    (∫ τ, bare β U (gauge τ V) ∂timeHaar C l) =
      halfWeight β U * slabWeight C β U V * halfWeight β V := by
  simp_rw [twist_kernel]
  rw [integral_mul_const,integral_const_mul]
  rfl

theorem gauge_composition (a b : Temporal g l) (V : Slice g l) :
    gauge a (gauge b V) = gauge (a*b) V := by
  ext1 e
  simp [YangMillsWilsonTransfer.gauge,mul_assoc]

/-- Each slab can be put in temporal gauge without changing its
plaquette traces, by transporting the successive endpoint gauges. -/
theorem transported_mixed (a τ : Temporal g l) (U V : Slice g l) (e : SpatialEdge l) :
    mixed (gauge a U) (gauge (a*τ) V) 1 e =
      a e.1 * mixed U V τ e * (a e.1)⁻¹ := by
  simp [mixed,YangMillsWilsonTransfer.gauge,mul_assoc]
end
end YangMillsSlabGaugeKernel
