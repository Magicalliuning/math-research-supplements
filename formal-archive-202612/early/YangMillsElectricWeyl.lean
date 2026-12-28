import Mathlib

namespace YangMillsElectricWeyl
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Scaled Weyl inversion on SU(2). The Jacobian sin²θ and normalized
character split into a bounded sinc in the spin and a common scalar factor. -/
theorem weyl_rescale {θ u y scale l : ℝ} (hs : 0<scale) (hl : 0<l)
    (hu : u=scale*θ) (hy : y=l/scale) :
    scale^2 * (Real.sin (l*θ) / (l*Real.sin θ))*(Real.sin θ)^2 =
      Real.sinc (y*u) * u^2 * Real.sinc θ := by
  subst u y
  by_cases hθ : θ=0
  · subst θ; simp
  by_cases hz : Real.sin θ=0
  · simp [hz, Real.sinc_of_ne_zero hθ]
  have arg : l/scale*(scale*θ)=l*θ := by field_simp
  rw [arg,Real.sinc_of_ne_zero (mul_ne_zero hl.ne' hθ),Real.sinc_of_ne_zero hθ]
  field_simp

/-- An L¹ remainder in the scaled angle variable bounds every spin
simultaneously. This also applies to pairs of angles with their product measure. -/
theorem uniform_inverse {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (u : I → X → ℝ) (hu : ∀ i x, |u i x|≤1)
    (hfg : Integrable (fun x => |f x-g x|) μ)
    (hf : ∀ i, Integrable (fun x => u i x*f x) μ)
    (hg : ∀ i, Integrable (fun x => u i x*g x) μ) (i : I) :
    |(∫ x,u i x*f x ∂μ)-(∫ x,u i x*g x ∂μ)| ≤ ∫ x, |f x-g x| ∂μ := by
  rw [←integral_sub (hf i) (hg i)]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono ((hf i).sub (hg i)).abs hfg
  intro x
  change |u i x*f x-u i x*g x| ≤ |f x-g x|
  rw [←mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i x)

theorem radial_polynomial (y z γ : ℝ) (hγ : γ≠0) :
    3/2-(y^2+z^2)/(2*γ)+y^2*z^2/(6*γ^2) =
      ((y^2/γ-3)*(z^2/γ-3))/6 := by field_simp; ring

/-- A shared integrable majorant turns the pointwise Maxwell limit into
the L¹ control required for the uniform one- and two-angle inversions. -/
theorem kernel_L1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (g h : X → ℝ) (ih : Integrable h μ)
    (mf : ∀ n, AEStronglyMeasurable (f n) μ) (mg : AEStronglyMeasurable g μ)
    (bound : ∀ n, ∀ᵐ x ∂μ, |f n x-g x|≤h x)
    (pointwise : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |f n x-g x| ∂μ) atTop (𝓝 0) := by
  have r := tendsto_integral_of_dominated_convergence h
    (F:=fun n x => |f n x-g x|) (f:=fun _ => (0:ℝ))
    (fun n => ((mf n).sub mg).norm) ih (fun n => by simpa using bound n)
    (pointwise.mono fun x hx => by simpa using (hx.sub_const (g x)).norm)
  simpa using r
end
end YangMillsElectricWeyl
