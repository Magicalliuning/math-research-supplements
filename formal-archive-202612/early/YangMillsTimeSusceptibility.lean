import YangMillsShiftedResolvent
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
namespace YangMillsShiftedResolvent
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section

def timeCorrelation (μ : Measure Spacetime) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in excited, ENNReal.ofReal (Real.exp (-(time p*t))) ∂μ

def timeIntegral (μ : Measure Spacetime) (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^n * Real.exp (-(s*t))) * timeCorrelation μ t

theorem gamma_kernel (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^n * Real.exp (-(b*t)))) =
      ENNReal.ofReal ((n.factorial:ℝ)/b^(n+1)) := by
  have hk : (0:ℝ) < (n:ℝ)+1 := by positivity
  have ev := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hb
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at ev
  rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by norm_cast,Real.rpow_natCast] at ev
  rw [one_div,inv_pow,inv_mul_eq_div] at ev
  have hi : IntegrableOn (fun t : ℝ => t^n * Real.exp (-(b*t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [ev]; positivity)
  have nn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => t^n * Real.exp (-(b*t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn,ev]

theorem timeIntegral_eq (μ : Measure Spacetime) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (n : ℕ) :
    timeIntegral μ s n =
      ∫⁻ p in excited, ENNReal.ofReal ((n.factorial:ℝ)/(s+time p)^(n+1)) ∂μ := by
  let f (t : ℝ) := ENNReal.ofReal (t^n * Real.exp (-(s*t)))
  let h (t : ℝ) (p : Spacetime) := ENNReal.ofReal (Real.exp (-(time p*t)))
  let ν := μ.restrict excited
  let τ := volume.restrict (Ioi (0:ℝ))
  have mf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
  have mh : Measurable (fun z : ℝ × Spacetime => h z.1 z.2) := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((time_meas.comp measurable_snd).mul measurable_fst).neg))
  calc
    _ = ∫⁻ t, ∫⁻ p, f t * h t p ∂ν ∂τ := by
      apply lintegral_congr
      intro t
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ p, ∫⁻ t, f t * h t p ∂τ ∂ν :=
      lintegral_lintegral_swap (((mf.comp measurable_fst).mul mh).aemeasurable)
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) excited_meas] with p hp
      change 0 < time p at hp
      rw [← gamma_kernel n (add_pos hs hp)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      change ENNReal.ofReal (t^n * Real.exp (-(s*t))) * ENNReal.ofReal (Real.exp (-(time p*t))) = _
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le),mul_assoc,← Real.exp_add]
      congr 3
      ring

theorem power_eq_timeIntegral (μ : Measure Spacetime) [IsFiniteMeasure μ] {s m : ℝ}
    (hs : 0 < s) (hm : 0 < m) (n : ℕ) :
    power μ s m n = ENNReal.ofReal ((s+m)^(n+1)/(n.factorial:ℝ)) * timeIntegral μ s n := by
  rw [timeIntegral_eq μ hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) excited_meas] with p hp
  change 0 < time p at hp
  have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [div_pow]
  field_simp

/-- A single common physical mass is equivalent to bounded subsequential factorially
normalized moments of the positive-energy Euclidean autocorrelation of every cyclic word. -/
theorem band_iff_time_integrals {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (R : T.Reconstructed)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    T.theory.energyMomentum.projection (band m) = 0 ↔
    ∀ w : List (T.labels.carrier × YangMills.TestFunction), ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((s+m)^(n+1)/(n.factorial:ℝ)) *
        timeIntegral (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1) s n ≤ K := by
  simpa only [power_eq_timeIntegral _ hs hm] using same_hierarchy_iff T R hs hm
end
end YangMillsShiftedResolvent
