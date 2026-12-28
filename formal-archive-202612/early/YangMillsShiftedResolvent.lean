import YangMillsInfrared
namespace YangMillsShiftedResolvent
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section

theorem time_meas : Measurable time := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
abbrev band (m : ℝ) := {p : Spacetime | 0 < time p ∧ time p < m}
def excited : Set Spacetime := {p : Spacetime | 0 < time p}
theorem excited_meas : MeasurableSet excited := measurableSet_lt measurable_const time_meas
def power (μ : Measure Spacetime) (s m : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ p in excited, ENNReal.ofReal (((s+m)/(s+time p))^(n+1)) ∂μ

/-- Bounded subsequential growth at a single strictly positive resolvent shift detects
the open spectral band. Vacuum mass and an atom exactly at the threshold are allowed. -/
theorem band_iff_powers (μ : Measure Spacetime) [IsFiniteMeasure μ] {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    μ (band m) = 0 ↔ ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop, power μ s m n ≤ K := by
  let ν := μ.restrict excited
  have res : ν {p | time p < m} = μ (band m) := by
    rw [Measure.restrict_apply (measurableSet_lt time_meas measurable_const)]
    congr 1; ext p
    exact and_comm
  constructor
  · intro hz
    have ae : ∀ᵐ p ∂ν, m ≤ time p := by simpa [ae_iff,not_le] using res.trans hz
    refine ⟨(μ univ).toNNReal, (Eventually.of_forall (fun n : ℕ => ?_)).frequently⟩
    calc
      power μ s m n ≤ ∫⁻ _p, (1:ℝ≥0∞) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae] with p hp
        apply ENNReal.ofReal_le_one.mpr
        exact pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ μ univ := by simpa [ν] using measure_mono (μ := μ) (subset_univ excited)
      _ = _ := (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  · rintro ⟨K,hK⟩
    let f (n : ℕ) (p : Spacetime) := ENNReal.ofReal (((s+m)/(s+time p))^(n+1))
    have hf (n : ℕ) : Measurable (f n) := ENNReal.measurable_ofReal.comp
      ((measurable_const.div (measurable_const.add time_meas)).pow_const _)
    have hfin : (∫⁻ p, liminf (fun n => f n p) atTop ∂ν) < ⊤ :=
      (lintegral_liminf_le hf).trans_lt ((liminf_le_of_frequently_le' hK).trans_lt ENNReal.coe_lt_top)
    have ae : ∀ᵐ p ∂ν, ¬ time p < m := by
      filter_upwards [ae_lt_top (Measurable.liminf hf) hfin.ne,ae_restrict_mem (μ := μ) excited_meas] with p hp hpos
      intro hlt
      change 0 < time p at hpos
      have hr : 1 < (s+m)/(s+time p) := (one_lt_div (by linarith)).mpr (by linarith)
      have lim := (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const (lt_trans zero_lt_one hr)
      have he : Tendsto (fun n => f n p) atTop (𝓝 ⊤) := by
        simpa only [f,pow_succ,Function.comp_def] using ENNReal.tendsto_ofReal_atTop.comp lim
      rw [he.liminf_eq] at hp
      exact lt_irrefl _ hp
    rw [← res]
    simpa [ae_iff] using ae

theorem same_hierarchy_iff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (R : T.Reconstructed)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    T.theory.energyMomentum.projection (band m) = 0 ↔
    ∀ w : List (T.labels.carrier × YangMills.TestFunction), ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop,
      power (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1) s m n ≤ K := by
  constructor
  · intro hz w
    apply (band_iff_powers _ hs hm).mp
    exact YangMillsInfrared.band_null_of_contraction _ m
      ((YangMillsInfrared.band_iff_word_contractions T R m).mp hz w)

  · intro hall
    apply YangMillsInfrared.projection_zero_of_contraction T R
    intro w
    exact YangMillsInfrared.contraction_of_band_null _ m ((band_iff_powers _ hs hm).mpr (hall w))

end
end YangMillsShiftedResolvent
