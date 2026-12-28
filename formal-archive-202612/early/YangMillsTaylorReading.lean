import YangMillsWilsonTaylor

namespace YangMillsWilsonTaylor
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette MeasureTheory
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem retention_cont (K : ℕ) (β : ℝ) :
    Continuous (retention (g := g) (l := l) K β) := by
  apply continuous_finsetProd
  intro p _
  have h : Continuous fun U : Configuration g l => β*(2-cost U p) :=
    continuous_const.mul (continuous_const.sub (cost_cont p))
  apply Continuous.div _ (Real.continuous_exp.comp h) (fun _ => (Real.exp_pos _).ne')
  exact continuous_finsetSum _ fun i _ => (h.pow i).div_const _

/-- The normalized tilted readout has the same unnormalized law as the finite
Taylor action, by actual_weights and the Gibbs density formula. -/
def readTaylor (C : WilsonFamily g) (K : ℕ) (β : ℝ) (F : Configuration g l → ℝ) :=
  (∫ U, retention K β U * F U ∂wilsonLaw g l β C.haar) /
    ∫ U : Configuration g l, retention K β U ∂wilsonLaw g l β C.haar

theorem reading_error (C : WilsonFamily g) (K : ℕ) {β ε : ℝ} (hb : 0 ≤ β)
    (budget : Fintype.card (Face l) * (Real.exp (2*β)/2^K) ≤ ε) (he : ε < 1)
    {F : Configuration g l → ℝ} (cF : Continuous F) :
    |readTaylor C K β F - ∫ U, F U ∂wilsonLaw g l β C.haar| ≤
      ε/(1-ε) * ∫ U, |F U| ∂wilsonLaw g l β C.haar := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := YangMillsReplica.law_probability C hb
  let q := retention (g := g) (l := l) K β
  let z := ∫ U, q U ∂μ
  have cq : Continuous q := retention_cont K β
  have hi : Integrable q μ := law_int C hb cq
  have hr (U) : 1-ε ≤ q U ∧ q U ≤ 1 := by
    have h := periodic_loss K hb U
    exact ⟨by linarith [h.2.2.trans budget], h.2.1⟩
  have hz : 1-ε ≤ z := by
    simpa [z] using integral_mono (μ := μ) (integrable_const (1-ε)) hi (fun U => (hr U).1)
  have hz' : z ≤ 1 := by
    simpa [z] using integral_mono (μ := μ) hi (integrable_const 1) (fun U => (hr U).2)
  have hpos : 0 < z := lt_of_lt_of_le (sub_pos.mpr he) hz
  have hnum : |∫ U, (q U-z)*F U ∂μ| ≤ ε * ∫ U, |F U| ∂μ := by
    calc
      _ ≤ ∫ U, |(q U-z)*F U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, ε * |F U| ∂μ := by
        apply integral_mono (law_int C hb (((cq.sub continuous_const).mul cF).abs))
          (law_int C hb (continuous_const.mul cF.abs))
        intro U
        change |(q U-z)*F U| ≤ ε * |F U|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hr U).1], by linarith [(hr U).2]⟩)
          (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have nid : (∫ U, (q U-z)*F U ∂μ) =
      (∫ U, q U*F U ∂μ)-z*(∫ U, F U ∂μ) := by
    simp_rw [sub_mul]
    have iq : Integrable (fun U => q U*F U) μ := law_int C hb (cq.mul cF)
    have iz : Integrable (fun U => z*F U) μ := (law_int C hb cF).const_mul z
    rw [integral_sub iq iz,integral_const_mul]
  change |(∫ U, q U * F U ∂μ)/z - ∫ U, F U ∂μ| ≤ _
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  rw [nid] at hnum
  calc
    _ ≤ (ε*(∫ U, |F U| ∂μ))/z := div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ (ε*(∫ U, |F U| ∂μ))/(1-ε) := by
      apply div_le_div_of_nonneg_left _ (sub_pos.mpr he) hz
      exact mul_nonneg (by linarith) (integral_nonneg fun _ => abs_nonneg _)
    _ = _ := by ring
end
end YangMillsWilsonTaylor
