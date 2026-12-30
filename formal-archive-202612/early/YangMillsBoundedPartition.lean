import YangMillsFisherZero

namespace YangMillsBoundedPartition
open Complex Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

/-- Any bounded, centered real action with positive second moment forces a
Fisher zero. The probability measure may be any original finite kinetic torus. -/
theorem susceptibility_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : X → ℝ) (hS : Measurable S)
    {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hrR : r < R)
    (cap : ∀ x, |S x| ≤ M) (centered : (∫ x, S x ∂μ) = 0)
    (large : 4*M/r < ∫ x, (S x)^2 ∂μ) :
    ∃ z ∈ ball (0:ℂ) R, complexMGF S μ z = 0 := by
  have prodBound (t : ℝ) (x : X) : t*S x ≤ |t| * M :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cap x) (abs_nonneg _))
  have domain : integrableExpSet S μ = univ := by
    apply eq_univ_of_forall
    intro t
    exact (integrable_const (μ := μ) (Real.exp (|t| * M))).mono'
      (Real.measurable_exp.comp (measurable_const.mul hS)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (prodBound t x))
  have interiorAll (w : ℂ) : w.re ∈ interior (integrableExpSet S μ) := by simp [domain]
  have deriv1 := iteratedDeriv_complexMGF (interiorAll 0) 1
  have deriv2 := iteratedDeriv_complexMGF (interiorAll 0) 2
  have d1 : deriv (complexMGF S μ) 0 = 0 := by
    simpa [integral_complex_ofReal,centered] using deriv1
  have d2 : iteratedDeriv 2 (complexMGF S μ) 0 = ((∫ x, (S x)^2 ∂μ : ℝ):ℂ) := by
    simpa [← Complex.ofReal_pow,integral_complex_ofReal] using deriv2
  apply YangMillsFisherZero.exists_zero _ (fun w => (analyticAt_complexMGF (interiorAll w)).differentiableAt)
    (by simp [complexMGF]) d1 hM hr hrR
  · intro w hw
    apply norm_complexMGF_le_mgf.trans
    have wr : |w.re| ≤ r := (Complex.abs_re_le_norm _).trans (by simpa [mem_closedBall,dist_zero_right] using hw)
    unfold mgf
    calc
      _ ≤ ∫ _ : X, Real.exp (M*r) ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (integrable_const _)
        (Filter.Eventually.of_forall fun x => Real.exp_le_exp.mpr ((prodBound w.re x).trans
          ((mul_le_mul_of_nonneg_right wr hM.le).trans_eq (mul_comm _ _))))
      _ = _ := by simp
  · rw [d2,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact large

end
end YangMillsBoundedPartition
