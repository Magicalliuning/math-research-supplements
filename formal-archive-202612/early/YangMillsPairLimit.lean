import YangMillsPairPatch
import YangMillsRestRotation
import Mathlib.Probability.Independence.CharacteristicFunction

namespace YangMillsPairLimit
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsLightfrontWindow YangMillsPairPatch YangMillsRestRotation
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Joint characteristic functions, rather than time marginals, transfer
a spacelike product of Hilbert packets to the four-momentum convolution. -/
theorem weak_of_cluster (μ ν : ProbabilityMeasure Spacetime) (ρ : ℕ → ProbabilityMeasure Spacetime)
    (cluster : ∀ a, Tendsto (fun n => charFun (ρ n : Measure Spacetime) a) atTop
      (𝓝 (charFun (μ : Measure Spacetime) a * charFun (ν : Measure Spacetime) a))) :
    Tendsto ρ atTop (𝓝 (pairLaw μ ν)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro a
  have h := congrFun (ProbabilityTheory.charFun_map_add_prod_eq_mul (μ := (μ : Measure Spacetime))
    (ν := (ν : Measure Spacetime))) a
  change charFun ((↑(μ.prod ν) : Measure (Spacetime × Spacetime)).map
    (fun z => z.1+z.2)) a = _ at h
  change Tendsto _ _ (𝓝 (charFun ((↑(μ.prod ν) : Measure (Spacetime × Spacetime)).map
    (fun z => z.1+z.2)) a))
  rw [h]
  exact cluster a

/-- A spectral hole is tested in the very same representation as the
normalized pair laws. Clustering and coverage are explicit inputs. -/
theorem gap_of_packet_limits {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (w : T.W0) {M : ℝ} (hM : 0<M)
    (detect : ∀ p ∈ visible T.energyMomentum, ∀ q ∈ visible T.energyMomentum,
      ∃ (μ ν : ProbabilityMeasure Spacetime) (ρ : ℕ → ProbabilityMeasure Spacetime),
        p ∈ (μ : Measure Spacetime).support ∧ q ∈ (ν : Measure Spacetime).support ∧
        (∀ n, (ρ n : Measure Spacetime) (closure (visible T.energyMomentum))ᶜ=0) ∧
        ∀ a, Tendsto (fun n => charFun (ρ n : Measure Spacetime) a) atTop
          (𝓝 (charFun (μ : Measure Spacetime) a*charFun (ν : Measure Spacetime) a)))
    (hole : rest M ∉ closure (visible T.energyMomentum)) :
    T.energyMomentum.projection (band (M/2)) = 0 := by
  apply gap_of_rest_hole T w hM _ hole
  intro p hp q hq
  obtain ⟨μ,ν,ρ,hp',hq',hc,hlim⟩ := detect p hp q hq
  exact add_in_support μ ν _ ρ (weak_of_cluster μ ν ρ hlim) hc hp' hq'

end
end YangMillsPairLimit
