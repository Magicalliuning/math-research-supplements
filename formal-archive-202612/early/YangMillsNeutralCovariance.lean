import YangMillsNeutralSource
namespace YangMillsNeutralSource
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def connected (C : WilsonFamily g) (t : ℝ) (J : Face l → ℂ) (F : Configuration g l → ℂ) :=
  let μ := wilsonLaw g l t C.haar
  (∫ U, Complex.exp (source J U)*F U ∂μ) - partitionRatio C t J * ∫ U, F U ∂μ

theorem connected_le_loss (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ)
    (F : Configuration g l → ℂ) (mf : Measurable F) (bf : ∀ U, ‖F U‖ ≤ 1) :
    ‖connected C t J F‖ ≤ 2*loss C t J := by
  let μ := wilsonLaw g l t C.haar
  let : IsProbabilityMeasure μ := law_probability C ht
  let Z (U : Configuration g l) := Complex.exp (source J U)
  have cz : Continuous Z := Complex.continuous_exp.comp (source_cont J)
  have iZ : Integrable Z μ := finite_continuous_integrable C ht cz
  have iF : Integrable F μ := (integrable_const (μ := μ) (1:ℝ)).mono' mf.aestronglyMeasurable
    (Eventually.of_forall bf)
  have iZF : Integrable (fun U => Z U*F U) μ := iZ.norm.mono' (cz.measurable.mul mf).aestronglyMeasurable
    (Eventually.of_forall fun U => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bf U))
  have err (U) : ‖(Z U-1)*F U‖ ≤ ‖Z U-1‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bf U)
  have iD : Integrable (fun U => (Z U-1)*F U) μ :=
    (iZ.sub (integrable_const (1:ℂ))).norm.mono' ((cz.measurable.sub measurable_const).mul mf).aestronglyMeasurable
      (Eventually.of_forall (fun U => by simpa only [Pi.sub_apply,Pi.one_apply,Real.norm_eq_abs,abs_norm] using err U))
  have hD : ‖∫ U, (Z U-1)*F U ∂μ‖ ≤ loss C t J :=
    (norm_integral_le_integral_norm _).trans (integral_mono iD.norm (iZ.sub (integrable_const (1:ℂ))).norm err)
  have hF : ‖∫ U, F U ∂μ‖ ≤ 1 := by
    apply (norm_integral_le_integral_norm _).trans
    simpa using integral_mono iF.norm (integrable_const (μ := μ) (1:ℝ)) bf
  let V := ∫ U, F U ∂μ
  have hx : connected C t J F = (∫ U, (Z U-1)*F U ∂μ) - (partitionRatio C t J -1)*V := by
    simp_rw [sub_mul,one_mul,integral_sub iZF iF]
    unfold connected V
    ring
  rw [hx]
  calc
    _ ≤ ‖∫ U, (Z U-1)*F U ∂μ‖ + ‖(partitionRatio C t J -1)*V‖ := norm_sub_le ..
    _ ≤ loss C t J + loss C t J := add_le_add hD (by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hF).trans (partition_close C ht J))
    _ = _ := by ring

theorem running_connected (C : WilsonFamily g) (W : WilsonRegularity C) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (J : Face l → ℂ), mass J ≤ R →
      ∀ F : Configuration g l → ℂ, Measurable F → (∀ U, ‖F U‖ ≤ 1) →
        ‖connected C (C.beta N p) J F‖ < ε := by
  filter_upwards [running_loss C W hR (half_pos hε), YangMillsInfrared.beta_eventually_exceeds W 0] with N hN h₀
  intro p l J hj F mf bf
  exact (connected_le_loss C (h₀ p).le J F mf bf).trans_lt (by linarith [hN p l J hj])

/-- A nonpositive real source part removes the exponential cost in the source norm.
This estimate allows the source strengths and the number of supported faces to grow. -/
theorem dissipative_loss (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ)
    (diss : ∀ p, (J p).re ≤ 0) : loss C t J ≤
      2 * ∑ p, ‖J p‖ * ∫ U, cost U p ∂wilsonLaw g l t C.haar := by
  let μ := wilsonLaw g l t C.haar
  have one (U : Configuration g l) : ‖Complex.exp (source J U)-1‖ ≤ 2*majorant J U := by
    have cre : (source J U).re ≤ 0 := by
      unfold source
      rw [Complex.re_sum]
      apply Finset.sum_nonpos
      intro p _
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
        mul_nonpos_of_nonpos_of_nonneg (diss p) (show 0 ≤ cost U p from (unitary_trace_cost_bounds _).1)
    have hn := norm_source J U
    by_cases h : ‖source J U‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_le h).trans (by linarith)
    · have hx := norm_sub_le (Complex.exp (source J U)) 1
      rw [Complex.norm_exp,norm_one] at hx
      linarith [Real.exp_le_one_iff.mpr cre]
  calc
    _ ≤ ∫ U, 2*majorant J U ∂μ := integral_mono (law_int C ht (((Complex.continuous_exp.comp
      (source_cont J)).sub continuous_const).norm)) ((law_int C ht (majorant_cont J)).const_mul _) one
    _ = _ := by rw [integral_const_mul,majorant_mean C ht J]

theorem dissipative_connected (C : WilsonFamily g) {t : ℝ} (ht : 0 ≤ t) (J : Face l → ℂ)
    (diss : ∀ p, (J p).re ≤ 0) (F : Configuration g l → ℂ)
    (mf : Measurable F) (bf : ∀ U, ‖F U‖ ≤ 1) :
    ‖connected C t J F‖ ≤ 4 * ∑ p, ‖J p‖ * ∫ U, cost U p ∂wilsonLaw g l t C.haar :=
  (connected_le_loss C ht J F mf bf).trans (by linarith [dissipative_loss C ht J diss])

end
end YangMillsNeutralSource
