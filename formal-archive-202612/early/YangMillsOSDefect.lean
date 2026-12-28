import YangMillsOSRatio

/-! Sharp one-sided bound on a signed heat defect by the actual positive
spectral weight below the proposed mass threshold. -/
namespace YangMillsOSDefect
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter YangMillsPhaseInfrared YangMillsOSRatio
open scoped Topology
noncomputable section

theorem scalar_window (r x : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    4*r * (x^n * ((1-x)*(r*x-1))) ≤ (r-1)^2 := by
  by_cases h : 0 ≤ (1-x)*(r*x-1)
  · have hb := mul_le_of_le_one_left h (pow_le_one₀ hx h1 (n:=n))
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*r by positivity)
    nlinarith only [hh,sq_nonneg (2*r*x-r-1)]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx n) (le_of_not_ge h))).trans (sq_nonneg _)

theorem scalar_sharp (r : ℝ) (hr : 1 < r) :
    let x := (r+1)/(2*r)
    1/r < x ∧ x < 1 ∧ 4*r * ((1-x)*(r*x-1)) = (r-1)^2 := by
  dsimp only
  have p : 0 < r := by linarith
  constructor
  · apply (div_lt_div_iff₀ p (by positivity)).mpr
    nlinarith only [mul_pos p (sub_pos.mpr hr)]
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  · field_simp
    ring

/-- Uniform over starting times, with the best coefficient at n=0. At E=0
the first difference cancels every vector in the zero-energy subspace. -/
theorem defect_le_weight (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    4 * Real.exp m * defect m (heat μ n) (heat μ (n+1)) (heat μ (n+2)) ≤
    (Real.exp m-1)^2 * μ.real {p | 0 < time p ∧ time p < m} := by
  let r := Real.exp m
  let B := {p : Spacetime | 0 < time p ∧ time p < m}
  have ht := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis
  have mb : MeasurableSet B := (measurableSet_lt measurable_const ht.measurable).inter
    (measurableSet_lt ht.measurable measurable_const)
  have cont : Continuous multiplier := Real.continuous_exp.comp (continuous_const.max ht).neg
  have bounds (p : Spacetime) : 0 ≤ multiplier p ∧ multiplier p ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left ..))⟩
  have ip (k : ℕ) : Integrable (fun p => multiplier p ^ k) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (cont.pow k).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      change ‖multiplier p ^ k‖ ≤ 1
      rw [Real.norm_of_nonneg (pow_nonneg (bounds p).1 _)]
      exact pow_le_one₀ (bounds p).1 (bounds p).2
  let d (k : ℕ) (p : Spacetime) := multiplier p^k - multiplier p^(k+1)
  have hi (k : ℕ) : Integrable (d k) μ := (ip k).sub (ip (k+1))
  let F (p : Spacetime) := 4*r * (r * d (n+1) p - d n p)
  have iF : Integrable F μ := (((hi (n+1)).const_mul r).sub (hi n)).const_mul _
  have rd (k : ℕ) : heat μ k - heat μ (k+1) = ∫ p, d k p ∂μ := (integral_sub (ip k) (ip (k+1))).symm
  have hF : 4*r * defect m (heat μ n) (heat μ (n+1)) (heat μ (n+2)) = ∫ p, F p ∂μ := by
    unfold F defect
    rw [integral_const_mul, integral_sub ((hi _).const_mul r) (hi _),integral_const_mul,← rd,← rd]
  have ph (p : Spacetime) : F p = 4*r * (multiplier p^n*((1-multiplier p)*(r*multiplier p-1))) := by
    simp only [F,d,pow_succ]
    ring
  change 4*r * _ ≤ (r-1)^2 * μ.real B
  rw [hF]
  calc
    _ ≤ ∫ p, B.indicator (fun _ => (r-1)^2) p ∂μ := by
      apply integral_mono iF ((integrable_const _).indicator mb)
      intro p
      rw [ph]
      by_cases h : p ∈ B
      · rw [indicator_of_mem h]
        exact scalar_window _ _ (Real.exp_pos _).le (bounds p).1 (bounds p).2 n
      · rw [indicator_of_notMem h]
        by_cases hp : time p ≤ 0
        · simp [multiplier,max_eq_left hp]
        · have hmp : m ≤ time p := le_of_not_gt (fun hm => h ⟨lt_of_not_ge hp,hm⟩)
          have hz : r * multiplier p ≤ 1 := by
            rw [multiplier,max_eq_right (le_of_not_ge hp),← Real.exp_add, Real.exp_le_one_iff]
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by dsimp [r]; positivity)
            (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (bounds p).1 _) (mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.mpr (bounds p).2) (sub_nonpos.mpr hz)))
    _ = _ := by rw [integral_indicator mb,setIntegral_const,smul_eq_mul,mul_comm]

/-- Applied to the published M_w u² positive-energy distribution estimate,
this bounds any three-time violation for that word and phase. -/
theorem defect_of_quadratic_weight (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (m K : ℝ) (n : ℕ) (hw : μ.real {p | 0 < time p ∧ time p < m} ≤ K*m^2) :
    4 * Real.exp m * defect m (heat μ n) (heat μ (n+1)) (heat μ (n+2)) ≤
      (Real.exp m-1)^2 * (K*m^2) :=
  (defect_le_weight μ m n).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))

end
end YangMillsOSDefect
