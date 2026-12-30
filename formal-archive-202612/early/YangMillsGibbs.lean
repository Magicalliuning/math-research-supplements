import YangMillsReplicaTags
import YangMillsInfrared

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def penalty (u : g.image) := 1-u.val.val.trace.re / ((g.n+1:ℕ):ℝ)

theorem penalty_one : penalty (1 : g.image) = 0 := by
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _ = 0
  simp
  rw [div_self (by positivity : (g.n:ℝ)+1 ≠ 0), sub_self]

theorem penalty_cont : Continuous (penalty (g := g)) := by
  unfold penalty
  apply Continuous.sub continuous_const
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)

theorem plaq_cont (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration g l => plaquette U x i j) := by
  unfold plaquette
  exact (continuous_apply _).mul ((continuous_apply _).mul
    ((continuous_apply _).inv.mul (continuous_apply _).inv))

theorem cost_cont (p : Face l) : Continuous (fun U : Configuration g l => cost U p) :=
  penalty_cont.comp (plaq_cont p.1 p.2.val.1 p.2.val.2)

theorem energy_cont : Continuous (wilsonEnergy (g := g) (l := l)) :=
  continuous_finsetSum _ (fun p _ => cost_cont p)

theorem law_int (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {F : Configuration g l → ℝ} (hF : Continuous F) : Integrable F (wilsonLaw g l β C.haar) := by
  have hi := finite_continuous_integrable C hβ (Complex.continuous_ofReal.comp hF)
  exact hi.re

theorem prior_int (C : WilsonFamily g) {F : Configuration g l → ℝ} (hF : Continuous F) :
    Integrable F (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  simpa [wilsonLaw, prior] using law_int C (β := 0) le_rfl hF

def raw (β : ℝ) (U : Configuration g l) := Real.exp (-β * wilsonEnergy U)
def part (C : WilsonFamily g) (l : ℕ+) (β : ℝ) := ∫ U, raw β U ∂prior C l

theorem part_pos (C : WilsonFamily g) (l : ℕ+) (β : ℝ) : 0 < part C l β := by
  let : IsProbabilityMeasure C.haar := C.probability
  exact integral_exp_pos (prior_int C (Real.continuous_exp.comp (continuous_const.mul energy_cont)))

theorem gibbs_integral (C : WilsonFamily g) (β : ℝ) (F : Configuration g l → ℝ) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) = (∫ U, raw β U * F U ∂prior C l) / part C l β := by
  let hZ := (part_pos C l β).le
  have hd : Measurable (fun U : Configuration g l => raw β U / part C l β) :=
    ((Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _).measurable
  change (∫ U, F U ∂(prior C l).withDensity (fun U => ENNReal.ofReal (raw β U / part C l β))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F, ← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  rw [ENNReal.toReal_ofReal (show 0 ≤ raw β U / part C l β from div_nonneg (Real.exp_pos _).le hZ), smul_eq_mul]
  ring

/-- An energy-preserving symmetry of the product prior preserves the original
normalized Wilson law, without any conditions on the beta parameter. -/
theorem law_preserving (C : WilsonFamily g) (β : ℝ) (f : Configuration g l ≃ᵐ Configuration g l)
    (hp : MeasurePreserving f (prior C l) (prior C l)) (he : ∀ U, wilsonEnergy (f U) = wilsonEnergy U) :
    MeasurePreserving f (wilsonLaw g l β C.haar) (wilsonLaw g l β C.haar) := by
  let d (U : Configuration g l) := ENNReal.ofReal (raw β U / part C l β)
  have hd (U) : d (f U) = d U := by simp only [d, raw, he]
  refine ⟨f.measurable, ?_⟩
  change ((prior C l).withDensity d).map f = (prior C l).withDensity d
  ext s hs
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (f.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (f.measurable hs), ← lintegral_indicator hs]
  have hh (U) : (f ⁻¹' s).indicator d U = s.indicator d (f U) := by
    by_cases h : f U ∈ s <;> simp [h, hd, Set.indicator, Set.mem_preimage]
  simp_rw [hh]
  exact (hp.lintegral_map_equiv (s.indicator d) f).symm

end
end YangMillsPlaquette
