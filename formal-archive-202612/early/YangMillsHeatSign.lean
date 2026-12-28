import Mathlib

namespace YangMillsHeatSign
open MeasureTheory
noncomputable section

/-- Increasing energy weights preserve a nonnegative integral when its
integrand changes sign only once, from negative to positive. -/
theorem single_crossing {E m : ℝ} (G w : ℝ → ℝ) (incr : Monotone w)
    (low : ∀ e ≤ m, G e ≤ 0) (high : ∀ e, m ≤ e → 0 ≤ G e) :
    w m * G E ≤ w E * G E := by
  rcases le_total E m with h | h
  · exact mul_le_mul_of_nonpos_right (incr h) (low _ h)
  · exact mul_le_mul_of_nonneg_right (incr h) (high _ h)

theorem nonnegative_moment (μ : Measure ℝ) (G w : ℝ → ℝ) (m : ℝ)
    (incr : Monotone w) (positive : 0 ≤ w m)
    (low : ∀ e ≤ m, G e ≤ 0) (high : ∀ e, m ≤ e → 0 ≤ G e)
    (intG : Integrable G μ) (intw : Integrable (fun e => w e * G e) μ)
    (base : 0 ≤ ∫ e, G e ∂μ) : 0 ≤ ∫ e, w e * G e ∂μ := by
  have h := integral_mono (intG.const_mul (w m)) intw (fun _ => single_crossing G w incr low high)
  rw [integral_const_mul] at h
  exact (mul_nonneg positive base).trans h

/-- The physical multiplier on nonnegative energy has precisely this
sign pattern around the proposed gap. -/
theorem heat_crossing {τ m E : ℝ} (ht : 0 < τ) (hE : 0 ≤ E) :
    let x := Real.exp (-τ*E)
    let a := Real.exp (-τ*m)
    (E ≤ m → (1-x)*(a-x) ≤ 0) ∧ (m ≤ E → 0 ≤ (1-x)*(a-x)) := by
  dsimp only
  have hx : 0 ≤ 1-Real.exp (-τ*E) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hE))
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])))
  · intro h
    exact mul_nonneg hx (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])))
end
end YangMillsHeatSign
