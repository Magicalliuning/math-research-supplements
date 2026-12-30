import YangMillsBoundedPartition
import YangMillsMagneticPath

namespace YangMillsMagneticSusceptibility
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory Metric YangMillsReplica YangMillsPlaquette YangMillsMagneticPath
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def kinetic (C : WilsonFamily g) (l : ℕ+) (β : ℝ) : Measure (Configuration g l) :=
  (prior C l).tilted (fun U => -β*electric U)

private theorem kinetic_int (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    Integrable (fun U : Configuration g l => Real.exp (-β*electric U)) (prior C l) :=
  prior_int C (Real.continuous_exp.comp (continuous_const.mul (energy_cont.sub magnetic_cont)))

theorem kinetic_probability (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (kinetic C l β) := by
  let : IsProbabilityMeasure C.haar := C.probability
  exact isProbabilityMeasure_tilted (kinetic_int C l β)

theorem diagonal_law (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    (kinetic C l β).tilted (fun U => -β*magnetic U) = wilsonLaw g l β C.haar := by
  unfold kinetic
  rw [tilted_tilted (kinetic_int C l β)]
  change (prior C l).tilted _ = (prior C l).tilted (fun U => -β*wilsonEnergy U)
  congr 1
  funext U
  change -β*(wilsonEnergy U-magnetic U) + -β*magnetic U = -β*wilsonEnergy U
  ring

/-- The Fisher test at the pure temporal end of the actual magnetic path.
B is the uniform bound on the centered action; the variance input is explicit. -/
theorem kinetic_zero (C : WilsonFamily g) (l : ℕ+) (β offset : ℝ) {B r R : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hrR : r < R)
    (cap : ∀ U : Configuration g l, |offset-magnetic U| ≤ B)
    (center : (∫ U, offset-magnetic U ∂kinetic C l β) = 0)
    (var : 4*B/r < ∫ U, (offset-magnetic U)^2 ∂kinetic C l β) :
    ∃ z ∈ ball (0:ℂ) R, complexMGF (fun U => offset-magnetic U) (kinetic C l β) z = 0 := by
  let : IsProbabilityMeasure (kinetic C l β) := kinetic_probability C l β
  exact YangMillsBoundedPartition.susceptibility_zero _ _ (continuous_const.sub magnetic_cont).measurable
    hB hr hrR cap center var

end
end YangMillsMagneticSusceptibility
