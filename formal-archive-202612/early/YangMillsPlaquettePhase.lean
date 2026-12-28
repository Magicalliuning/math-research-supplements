import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

namespace YangMillsPlaquettePhase
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- For the antipodal angular pair in the conditional SU(2) marginal. -/
theorem cosh_shrink {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    Real.exp (-t*z)*Real.cosh z ≤ Real.cosh ((1-t)*z) := by
  rw [Real.cosh_eq,Real.cosh_eq,mul_div_assoc',mul_add,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · apply Real.exp_le_exp.mpr; linarith
  · apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ht hz]

/-- Geometric concavity of a three-sphere latitude along a chord ending
in [-1,1]. Squaring first keeps the endpoint cases. -/
theorem latitude_chord {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ht : 0 ≤ t) (h1 : t ≤ 1) :
    (1-t)*Real.sqrt (1-x^2) ≤ Real.sqrt (1-((1-t)*x+t*y)^2) := by
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  have nx : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ax.2) (show 0 ≤ 1+x by linarith [ax.1])]
  have ny : 0 ≤ 1-y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ay.2) (show 0 ≤ 1+y by linarith [ay.1])]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt nx]
  nlinarith [mul_nonneg ht ny,mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1)) (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1)) nx]

/-- Two bounded monotone functions whose difference is the density
control the total error of a shifted grid by telescoping. -/
private theorem mono_grid (f : ℝ → ℝ) (m : Monotone f) (x h v : ℝ)
    (v0 : 0 ≤ v) (vh : v ≤ h) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, (f (x+j*h+v)-f (x+j*h)) ∧
    (∑ j ∈ Finset.range n, (f (x+j*h+v)-f (x+j*h))) ≤ f (x+n*h)-f x := by
  constructor
  · exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (m (by linarith))
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have he : f (x+n*h+v) ≤ f (x+(n+1:ℕ)*h) := by
        apply m
        push_cast
        linarith
      linarith

theorem grid_variation (a b : ℝ → ℝ) (ma : Monotone a) (mb : Monotone b)
    (x h v M : ℝ) (v0 : 0 ≤ v) (vh : v ≤ h) (n : ℕ)
    (ba : a (x+n*h)-a x ≤ M) (bb : b (x+n*h)-b x ≤ M) :
    |(∑ j ∈ Finset.range n, (a (x+j*h+v)-b (x+j*h+v))) -
      ∑ j ∈ Finset.range n, (a (x+j*h)-b (x+j*h))| ≤ M := by
  have ea := mono_grid a ma x h v v0 vh n
  have eb := mono_grid b mb x h v v0 vh n
  simp only [Finset.sum_sub_distrib] at *
  exact abs_le.mpr ⟨by linarith [ea.1,eb.2],by linarith [ea.2,eb.1]⟩

/-- Average over the shift to compare a grid with the mass of a density.
For normalized uniform offsets, the average multiplied by the mesh is one. -/
theorem fold_density {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hi : Integrable f μ) {v m h : ℝ} (hh : 0 ≤ h)
    (osc : ∀ x, |v-f x| ≤ m) (mass : h*(∫ x, f x ∂μ)=1) : |h*v-1| ≤ h*m := by
  have lo := integral_mono (integrable_const (v-m)) hi (fun x => by have := (abs_le.mp (osc x)).2; linarith)
  have up := integral_mono hi (integrable_const (v+m)) (fun x => by have := (abs_le.mp (osc x)).1; linarith)
  simp only [integral_const,probReal_univ,one_smul] at lo up
  rw [← mass,← mul_sub,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hh

/-- A simultaneous product of two individually high-frequency phases can
equal any original fixed-frequency phase, pointwise. -/
theorem difference_readout (s t z : ℝ) :
    Complex.exp ((-(t*z) : ℝ)*Complex.I) * Complex.exp ((((t+s)*z) : ℝ)*Complex.I) =
      Complex.exp (((s*z) : ℝ)*Complex.I) := by
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

end
end YangMillsPlaquettePhase
