import Mathlib

/-! Comparison of normalized ring moments after replacing two transition
densities by 1. The reference measure contains the two independent open blocks. -/
namespace YangMillsTemporalCuts
open MeasureTheory Finset
noncomputable section

theorem pair_error {u v ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1)
    (hu : |u-1| ≤ ε) (hv : |v-1| ≤ ε) : |u*v-1| ≤ 3*ε := by
  have hv' : |v| ≤ 1+ε := by
    have h := abs_add_le (v-1) 1
    rw [sub_add_cancel,abs_one] at h
    linarith
  calc
    _ = |(u-1)*v + (v-1)| := by congr 1; ring
    _ ≤ |u-1| * |v| + |v-1| := by simpa only [abs_mul] using abs_add_le ((u-1)*v) (v-1)
    _ ≤ ε*(1+ε)+ε := add_le_add (mul_le_mul hu hv' (abs_nonneg _) he) hv
    _ ≤ 3*ε := by nlinarith [mul_le_mul_of_nonneg_left hs he]

theorem normalize_error {x y z ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/12)
    (hxy : |x-y| ≤ 3*ε) (hz : |z-1| ≤ 3*ε) (hy : |y| ≤ 1) :
    |x/z-y| ≤ 8*ε := by
  have zl : 3/4 ≤ z := by have := (abs_le.mp hz).1; linarith
  have zp : 0 < z := by linarith
  have h : |x-y*z| ≤ 6*ε := calc
    _ = |(x-y)-y*(z-1)| := by congr 1; ring
    _ ≤ |x-y| + |y| * |z-1| := by simpa only [abs_mul] using abs_sub (x-y) (y*(z-1))
    _ ≤ 3*ε+1*(3*ε) := add_le_add hxy (mul_le_mul hy hz (abs_nonneg _) (by norm_num))
    _ = _ := by ring
  rw [show x/z-y = (x-y*z)/z by field_simp,abs_div,abs_of_pos zp]
  apply (div_le_iff₀ zp).mpr
  nlinarith [mul_le_mul_of_nonneg_right zl he]

variable {X : Type*} [MeasurableSpace X]

theorem ring_moment (μ : Measure X) [IsProbabilityMeasure μ] (u v F : X → ℝ)
    (mu : Measurable u) (mv : Measurable v) (mF : Measurable F)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/12)
    (hu : ∀ x, |u x-1| ≤ ε) (hv : ∀ x, |v x-1| ≤ ε) (hf : ∀ x, |F x| ≤ 1) :
    |(∫ x, (u x*v x)*F x ∂μ)/(∫ x, u x*v x ∂μ) - ∫ x, F x ∂μ| ≤ 8*ε := by
  let W := fun x => u x*v x
  have hw (x) : |W x-1| ≤ 3*ε := pair_error he (by linarith) (hu x) (hv x)
  have wb (x) : |W x| ≤ 2 := by
    have h := abs_add_le (W x-1) 1
    rw [sub_add_cancel,abs_one] at h
    linarith [hw x]
  have bounded {f : X → ℝ} {b : ℝ} (mf : Measurable f) (bf : ∀ x, |f x| ≤ b) : Integrable f μ :=
    (integrable_const (μ := μ) b).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall bf)
  have bound {f : X → ℝ} {b : ℝ} (bf : ∀ x, |f x| ≤ b) : |∫ x, f x ∂μ| ≤ b := by
    calc
      _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, b ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall bf)
      _ = b := by simp
  have wf : Integrable (fun x => W x * F x) μ := bounded ((mu.mul mv).mul mF) (b := 2) fun x => by
    rw [abs_mul]; simpa using mul_le_mul (wb x) (hf x) (abs_nonneg _) (by norm_num)
  apply normalize_error he hs
  · rw [← integral_sub wf (bounded mF hf)]
    apply bound
    intro x
    rw [← sub_one_mul, abs_mul]
    simpa using mul_le_mul (hw x) (hf x) (abs_nonneg _) (by positivity)
  · have hint := integral_sub (show Integrable W μ from bounded (mu.mul mv) wb) (integrable_const (μ := μ) (1:ℝ))
    have h := bound hw
    rw [hint] at h
    simpa using h
  · exact bound hf

end
end YangMillsTemporalCuts
