import YangMillsTimeStencil
import YangMillsResponse

namespace YangMillsMagneticPath
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory YangMillsWilsonLink YangMillsPlaquette YangMillsReplica
open YangMillsCut YangMillsResponse YangMillsTimeStencil
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def magnetic (U : Configuration g l) := ∑ p : Face l, if p.2.val.2 = timeAxis then 0 else cost U p
def electric (U : Configuration g l) := wilsonEnergy U-magnetic U

theorem electric_faces (U : Configuration g l) :
    electric U = ∑ p : Face l, if p.2.val.2 = timeAxis then cost U p else 0 := by
  change (∑ p : Face l, cost U p)-(∑ p : Face l, if p.2.val.2 = timeAxis then 0 else cost U p) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.2.val.2 = timeAxis <;> simp [h]

theorem magnetic_cont : Continuous (magnetic (g := g) (l := l)) := by
  apply continuous_finsetSum
  intro p _
  by_cases h : p.2.val.2 = timeAxis
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]; exact cost_cont p

def readAt (C : WilsonFamily g) (β s : ℝ) (F : Configuration g l → ℂ) :=
  avg (prior C l) (fun U => -β*electric U) magnetic s F

/-- The diagonal of this finite-volume deformation reads exactly the source F
with its original coefficients, normalization, and temporal plaquette coupling. -/
theorem physical_reading (C : WilsonFamily g) (β : ℝ) (F : Configuration g l → ℂ) :
    readAt C β β F = ∫ U, F U ∂wilsonLaw g l β C.haar := by
  have same (U : Configuration g l) : YangMillsResponse.weight (fun V => -β*electric V) magnetic β U = raw β U := by
    unfold YangMillsResponse.weight electric raw
    congr 1
    ring
  unfold readAt avg num
  simp_rw [same]
  rw [gibbs_complex]
  simp [part,integral_complex_ofReal]

theorem response_at (C : WilsonFamily g) (β s : ℝ) (F G : Configuration g l → ℂ)
    (cF : Continuous F) (cG : Continuous G) :
    HasDerivAt (fun s => cov (readAt C β s) F G)
      (-third (readAt C β s) F G (fun U => (magnetic U:ℂ))) s := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  exact cov_deriv (prior C l) (continuous_const.mul (energy_cont.sub magnetic_cont)) magnetic_cont cF cG s

end
end YangMillsMagneticPath
