import Mathlib

open MeasureTheory

namespace Recovery

/-- On the low window charge the difference to the first moment.
On its complement charge it to an earlier heat measurement. -/
theorem split (u t M : ℝ) (hu : 0 ≤ u) (ht : 0 < t) :
    Real.exp (-t*u) - Real.exp (-(2*t)*u) ≤
    t * (if t*u ≤ M then u else 0) + Real.exp (-M/2) * Real.exp (-(t/2)*u) := by
  split_ifs with h
  · have h1 : Real.exp (-t*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 := Real.add_one_le_exp (-t*u)
    have h3 : Real.exp (-t*u) * (1 - Real.exp (-t*u)) ≤ 1 * (1 - Real.exp (-t*u)) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : Real.exp (-(2*t)*u) = Real.exp (-t*u) * Real.exp (-t*u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hp := mul_pos (Real.exp_pos (-M/2)) (Real.exp_pos (-(t/2)*u))
    rw [h4]
    linarith only [h2, h3, hp]
  · rw [mul_zero, zero_add, ← Real.exp_add]
    exact (sub_le_self _ (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr (by linarith))

/-- A finite-window first moment forced by three heat readings.
The threshold M is in rescaled energy units. -/
theorem moment_lower (μ : Measure ℝ) (t M c : ℝ) (ht : 0 < t)
    (support : ∀ᵐ u ∂μ, 0 ≤ u)
    (a : Integrable (fun u => Real.exp (-t*u)) μ)
    (b : Integrable (fun u => Real.exp (-(2*t)*u)) μ)
    (d : Integrable (fun u => Real.exp (-(t/2)*u)) μ)
    (w : Integrable (fun u => if t*u ≤ M then u else 0) μ)
    (excess : c ≤ (∫ u, Real.exp (-t*u) ∂μ) - (∫ u, Real.exp (-(2*t)*u) ∂μ) -
        Real.exp (-M/2) * (∫ u, Real.exp (-(t/2)*u) ∂μ)) :
    c/t ≤ ∫ u, (if t*u ≤ M then u else 0) ∂μ := by
  have k := integral_mono_ae (a.sub b)
    ((w.const_mul t).add (d.const_mul (Real.exp (-M/2))))
    (support.mono (fun u hu => split u t M hu ht))
  simp only [Pi.sub_apply, Pi.add_apply, integral_sub a b,
    integral_add (w.const_mul t) (d.const_mul (Real.exp (-M/2))),
    integral_const_mul] at k
  rw [div_le_iff₀ ht]
  linarith only [k, excess]

end Recovery
#print axioms Recovery.split
#print axioms Recovery.moment_lower
