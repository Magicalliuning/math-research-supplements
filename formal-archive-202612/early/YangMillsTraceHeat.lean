import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

namespace YangMillsTraceHeat
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem kernel_cap (k : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    t^k * Real.exp (-(u*t)) ≤ k.factorial / u^k := by
  have hf : (0:ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (u*t) (mul_nonneg hu.le ht) k)
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu k)).mpr
  simpa only [mul_pow,mul_comm] using h

theorem kernel_limit (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ => t^k * Real.exp (-(u*t))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hu)).div_const (u^k)
  rw [zero_div] at h
  apply h.congr
  intro t
  change (u*t)^k * Real.exp (-(u*t)) / u^k = _
  rw [mul_pow]
  field_simp

/-- The measure may already be exponentially damped at a fixed positive
time. Only its inverse moment and positivity of energy are needed. -/
theorem heat_of_inverse_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : X → ℝ) (hu : Measurable u) (hp : ∀ᵐ x ∂μ, 0 < u x) (k : ℕ)
    (hi : Integrable (fun x => ((u x)^k)⁻¹) μ) :
    Tendsto (fun t : ℝ => t^k * ∫ x, Real.exp (-(u x*t)) ∂μ) atTop (𝓝 0) := by
  let F (t : ℝ) (x : X) := t^k * Real.exp (-(u x*t))
  have me (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp ((hu.mul_const t).neg))).aestronglyMeasurable
  have dom : ∀ᶠ t : ℝ in atTop, ∀ᵐ x ∂μ, ‖F t x‖ ≤ (k.factorial:ℝ)*((u x)^k)⁻¹ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le)]
    exact kernel_cap k ht hx
  have point : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) atTop (𝓝 0) :=
    hp.mono fun _ hx => kernel_limit k hx
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ : X => (0:ℝ)) (fun x => (k.factorial:ℝ)*((u x)^k)⁻¹)
    (Filter.Eventually.of_forall me) dom (hi.const_mul _) point
  simpa only [F,integral_const_mul,integral_zero] using h
end
end YangMillsTraceHeat
