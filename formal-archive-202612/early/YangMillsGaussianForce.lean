import Mathlib

namespace YangMillsGaussianForce
open MeasureTheory
noncomputable section

/-- In the SU(2) fundamental representation left rotation by a unit
imaginary quaternion varies a single normalized plaquette trace as
a cos(t)+b sin(t), in either link orientation. -/
theorem face_second (a b : ℝ) :
    HasDerivAt (fun t => a * Real.sin t - b * Real.cos t) a 0 := by
  convert! ((Real.hasDerivAt_sin (0:ℝ)).const_mul a).sub ((Real.hasDerivAt_cos (0:ℝ)).const_mul b) using 1
  simp

theorem face_first (a b t : ℝ) :
    HasDerivAt (fun t => 1-(a*Real.cos t + b*Real.sin t))
      (a*Real.sin t - b*Real.cos t) t := by
  convert! (hasDerivAt_const t (1:ℝ)).sub
    (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)) using 1
  ring

/-- No factor for the number of parallel, nonincident pivots. -/
theorem curvature_defect {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → Fin 6 → ℝ)
    (mass : ∑ i, w i = 1) :
    6 - (∑ i, w i * ∑ p, a i p) = ∑ i, w i * ∑ p, (1-a i p) := by
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,mass,one_mul]
  norm_num

/-- Conditional Gaussian Stein estimate. The external density or
conditioning may be arbitrary. The hypothesis is the integration-by-parts
identity for the actual score, applied to a Gaussian Stein solution. -/
theorem stein_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H der : Ω → ℝ) (target reading v M : ℝ)
    (cap : ∀ p, H p ≤ v) (grad : ∀ p, |der p| ≤ M)
    (integ : Integrable (fun p => v-H p) μ)
    (idn : reading-target=∫ p, (v-H p)*der p ∂μ) :
    |reading-target| ≤ M*∫ p, (v-H p) ∂μ := by
  rw [idn, ←integral_const_mul]
  calc
    _ ≤ ∫ p, ‖(v-H p)*der p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integ.const_mul M)
      apply Filter.Eventually.of_forall
      intro p
      change ‖(v-H p)*der p‖ ≤ M*(v-H p)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cap p)),mul_comm M]
      exact mul_le_mul_of_nonneg_left (grad p) (sub_nonneg.mpr (cap p))
end
end YangMillsGaussianForce
