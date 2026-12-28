import YangMillsTraceHeat
import Mathlib

namespace YangMillsTraceInfraredSlopes
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- A fixed physical heat difference gains one power of time for each
factor, using the same inverse moment of the original measure. -/
theorem filtered_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : X → ℝ) (me : Measurable E) (pos : ∀ᵐ p ∂μ, 0 < E p)
    {τ : ℝ} (ht : 0 < τ) (b l : ℕ)
    (moment : Integrable (fun p => ((E p)^b)⁻¹) μ) :
    Tendsto (fun t : ℝ => t^(b+l) * ∫ p, (1-Real.exp (-τ*E p))^l *
      Real.exp (-(E p*t)) ∂μ) atTop (𝓝 0) := by
  let F := fun t p => t^(b+l) * ((1-Real.exp (-τ*E p))^l * Real.exp (-(E p*t)))
  let C : ℝ := ((b+l).factorial:ℝ)*τ^l
  have meas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    unfold F
    exact (measurable_const.mul (((measurable_const.sub
      (Real.continuous_exp.measurable.comp (me.const_mul _))).pow_const _).mul
      (Real.continuous_exp.measurable.comp ((me.mul_const t).neg)))).aestronglyMeasurable
  have bound : ∀ᶠ t : ℝ in atTop, ∀ᵐ p ∂μ, ‖F t p‖ ≤ C*((E p)^b)⁻¹ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    filter_upwards [pos] with p hp
    have lo : 0 ≤ 1-Real.exp (-τ*E p) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ht hp]))
    have up : 1-Real.exp (-τ*E p) ≤ τ*E p := by linarith [Real.add_one_le_exp (-τ*E p)]
    have k := YangMillsTraceHeat.kernel_cap (b+l) h hp
    rw [Real.norm_of_nonneg (show 0 ≤ F t p from mul_nonneg (pow_nonneg h _) (mul_nonneg (pow_nonneg lo _) (Real.exp_pos _).le))]
    calc
      F t p = (t^(b+l)*Real.exp (-(E p*t)))*(1-Real.exp (-τ*E p))^l := by unfold F; ring
      _ ≤ (((b+l).factorial:ℝ)/(E p)^(b+l))*(τ*E p)^l :=
        mul_le_mul k (pow_le_pow_left₀ lo up l) (pow_nonneg lo _) (by positivity)
      _ = C*((E p)^b)⁻¹ := by unfold C; rw [pow_add,mul_pow]; field_simp
  have pt : ∀ᵐ p ∂μ, Tendsto (fun t => F t p) atTop (𝓝 0) := by
    filter_upwards [pos] with p hp
    convert! (YangMillsTraceHeat.kernel_limit (b+l) hp).mul_const ((1-Real.exp (-τ*E p))^l) using 1
    · ext t; unfold F; ring
    · ring
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0:ℝ))
    (fun p => C*((E p)^b)⁻¹) (.of_forall meas) bound (moment.const_mul C) pt
  simpa only [F,integral_const_mul,integral_zero] using lim

/-- The rate applies to infinitely many adjacent readings at the same
fixed time step, with no assumption of regular variation at low energy. -/
theorem often_strict {D : ℕ → ℝ} (positive : ∀ k, 0 < D k) (s : ℕ)
    (lim : Tendsto (fun k : ℕ => (k:ℝ)^s * D k) atTop (𝓝 0)) :
    ∃ᶠ k : ℕ in atTop, D (k+1)/D k < ((k:ℝ)/(k+1))^s := by
  apply frequently_atTop.mpr
  intro N
  by_contra! h
  let K := N+1
  let F := fun k : ℕ => (k:ℝ)^s*D k
  have step (k : ℕ) (hk : N ≤ k) : F k ≤ F (k+1) := by
    have v := h k hk
    rw [div_pow,div_le_div_iff₀ (by positivity) (positive k)] at v
    simpa [F,mul_comm] using v
  have mono (k : ℕ) : F K ≤ F (K+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (step (K+k) (by dsimp [K]; omega))
  have pK : 0 < F K := mul_pos (pow_pos (by dsimp [K]; positivity) _) (positive _)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (lim.eventually (Iio_mem_nhds pK))
  exact (not_lt_of_ge (mono n)) (hn (K+n) (Nat.le_add_left ..))
end
end YangMillsTraceInfraredSlopes
