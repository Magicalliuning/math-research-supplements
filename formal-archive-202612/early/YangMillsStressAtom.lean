import YangMillsStressShell

namespace YangMillsStressAtom
open MeasureTheory Filter Set YangMillsStressShell
open scoped Topology Interval
noncomputable section

def cdf (s : NNReal) (e : ℝ) := ∫ x in (0:ℝ)..e, (radius s x)^5

theorem continuous_cdf (e : ℝ) : Continuous (fun s : NNReal => cdf s e) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : NNReal × ℝ => (Real.sqrt (p.2^2-(p.1:ℝ)))^5)
  fun_prop

theorem below_mass {s : NNReal} {e : ℝ} (he : 0≤e) (h : e<Real.sqrt s) :
    cdf s e=0 := by
  unfold cdf
  have vanish : ∀ x ∈ uIcc 0 e, (radius s x)^5 = (0:ℝ) := by
    intro x hx
    rw [uIcc_of_le he] at hx
    have hs := (sq_lt_sq₀ he (Real.sqrt_nonneg (s:ℝ))).mpr h
    rw [Real.sq_sqrt s.coe_nonneg] at hs
    have hx' := (sq_le_sq₀ hx.1 he).mpr hx.2
    simp [radius,Real.sqrt_eq_zero_of_nonpos (by linarith : x^2-(s:ℝ)≤0)]
  rw [intervalIntegral.integral_congr vanish]
  simp

/-- On a finite low-mass slice of the longitudinal measure, the exact
scaled energy-window coefficient detects just its zero-mass atom.
The angular factor 2π is applied after this radial identity. -/
theorem atom_reading (ν : Measure NNReal) [IsFiniteMeasure ν] :
    Tendsto (fun e : ℝ => (∫ s, cdf s e ∂ν)/e^6) (𝓝[>] 0)
      (𝓝 (ν.real {0}/6)) := by
  let F (e : ℝ) (s : NNReal) := cdf s e/e^6
  let atom := ({0} : Set NNReal).indicator (fun _ => (1/6:ℝ))
  have me (e : ℝ) : AEStronglyMeasurable (F e) ν :=
    ((continuous_cdf e).div_const _).aestronglyMeasurable
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
  have bound : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ s ∂ν, ‖F e s‖ ≤ 1/6 := by
    filter_upwards [pos] with e he
    apply ae_of_all
    intro s
    have hn : 0 ≤ cdf s e := intervalIntegral.integral_nonneg he.le (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) 5)
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (pow_nonneg he.le _))]
    apply (div_le_iff₀ (pow_pos he 6)).mpr
    change (∫ x in (0:ℝ)..e, (radius s x)^5) ≤ 1/6*e^6
    linarith [longitudinal_cap s.coe_nonneg he.le]
  have point (s : NNReal) : Tendsto (fun e => F e s) (𝓝[>] 0) (𝓝 (atom s)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : s=0
    · subst s
      filter_upwards [pos] with e he
      simp only [atom,Set.indicator_of_mem (Set.mem_singleton _),F,cdf,NNReal.coe_zero,massless_weight he.le]
      field_simp
    · have hs : (0:ℝ)<s := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
      have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e<Real.sqrt s :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr hs))
      filter_upwards [pos,small] with e he h
      simp [atom,hz,F,below_mass he.le h]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := ν) (F := F) (f := atom)
    (fun _ => (1/6:ℝ)) (Filter.Eventually.of_forall me) bound (integrable_const _) (ae_of_all _ point)
  simpa only [F,atom,integral_indicator (measurableSet_singleton _),setIntegral_const,
    smul_eq_mul,div_eq_mul_inv,integral_mul_const,one_mul] using lim
end
end YangMillsStressAtom
