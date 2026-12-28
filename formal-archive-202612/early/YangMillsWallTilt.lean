import Mathlib

namespace YangMillsWallTilt
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Under a tilted product cell, the cost of the squared regression error
uses the second moment of the density and the fourth centered moment
under product Haar. This integral inequality needs no cell mass lower bound. -/
theorem tilted_loss (h f : Ω → ℝ) {s : ℝ}
    (h2 : Integrable (fun x => h x ^ 2) μ)
    (f4 : Integrable (fun x => f x ^ 4) μ)
    (hf : Integrable (fun x => h x * (f x)^2) μ) :
    2*s*(∫ x, h x*(f x)^2 ∂μ) ≤ s^2*(∫ x, (h x)^2 ∂μ)+(∫ x, (f x)^4 ∂μ) := by
  have hi := integral_mono ((hf.const_mul (2*s))) ((h2.const_mul (s^2)).add f4)
    (fun x => show 2*s*(h x*f x^2) ≤ s^2*h x^2+f x^4 by
      nlinarith [sq_nonneg (s*h x-f x^2)])
  simpa only [Pi.add_apply,integral_add (h2.const_mul (s^2)) f4,integral_const_mul] using hi

/-- The actual finite regression value is the sum of squared unnormalized
correlations divided by the corresponding cell masses. -/
theorem coded_variance (n : ℕ) (p a v : Fin n → ℝ)
    (pos : ∀ i, 0<p i) (hn : ∀ i, a i=p i*v i) :
    ∑ i, (a i)^2/p i = ∑ i, p i*(v i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hn]
  field_simp [(pos i).ne']

/-- With M proportional to R³, the square-root-in-M error budget
β⁴ R³ δ² reaches the R⁻⁸ target at δ² ≤ 1/(β⁴R¹¹). -/
theorem mesh_scale {b R delta : ℝ} (hb : 0<b) (hr : 0<R)
    (h : delta^2 ≤ 1/(b^4*R^11)) : b^4*R^3*delta^2 ≤ 1/R^8 := by
  calc
    _ ≤ b^4*R^3*(1/(b^4*R^11)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end YangMillsWallTilt
