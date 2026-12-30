import Mathlib

open MeasureTheory
namespace WilsonContact

/-- Apply reverse triangle before discarding small roots. -/
theorem radial (z : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    |‖z‖ - v| ≤ ‖z - (v : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv] using
    abs_norm_sub_norm_le z (v : ℂ)

/-- A reciprocal root a is kept only if a*u ≤ 1. -/
noncomputable def kept (u a v : ℝ) : ℝ := if a*u ≤ 1 then 1-a*v else 1

theorem near {u a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (h : v ≤ 2*u) :
    |kept u a v| ≤ 1 := by
  unfold kept
  split
  · rw [abs_le]
    constructor <;> nlinarith
  · simp

theorem far {u a v : ℝ} (ha : 0 ≤ a) (h : 2*u ≤ v) :
    |kept u a v| ≤ |1-a*v| := by
  unfold kept
  split
  · exact le_rfl
  · rw [abs_one]
    exact le_trans (by nlinarith : (1:ℝ) ≤ -(1-a*v)) (neg_le_abs _)

theorem discard {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {u v : ℝ} (hv : 0 ≤ v) (k : ℕ) (hu : 0 ≤ u) :
    (2*u)^(2*k) * (∏ i ∈ s, |kept u (a i) v|)^2 ≤
    (if v ≤ 2*u then (2*u)^(2*k) else 0) +
    v^(2*k) * (∏ i ∈ s, |1-a i*v|)^2 := by
  split
  next h =>
    have h1 : (∏ i ∈ s, |kept u (a i) v|) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => near (ha i) hv h)
    have h0 : 0 ≤ ∏ i ∈ s, |kept u (a i) v| := by positivity
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  next h =>
    rw [zero_add]
    have hp := Finset.prod_le_prod (s := s) (fun i _ => abs_nonneg (kept u (a i) v))
       (fun i _ => far (ha i) (le_of_not_ge h))
    gcongr
    exact (le_of_not_ge h)

theorem spectral_split {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} {t A C : ℝ} (ht : 0 ≤ t)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (point : ∀ᵐ x ∂μ, t*f x ≤ g x + h x)
    (cost : A ≤ ∫ x, f x ∂μ) (mass : (∫ x, g x ∂μ) ≤ t*A/2)
    (weight : (∫ x, h x ∂μ) ≤ C) : t*A/2 ≤ C := by
  have hs := integral_mono_ae (hf.const_mul t) (hg.add hh) point
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_add hg hh] at hs
  linarith [mul_le_mul_of_nonneg_left cost ht]

theorem perturb {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S T : E → F) (w : E)
    {a s C M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hw : 1 ≤ ‖w‖)
    (hs : s*‖w‖ ≤ ‖S w‖) (hc : ‖T w‖ ≤ C*‖w‖) (h : M+C ≤ a*s) :
    M ≤ ‖T w + a • S w‖ := by
  have hh := norm_sub_le (T w + a • S w) (T w)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hh
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg w), mul_le_mul_of_nonneg_left hs ha]

#print axioms radial
#print axioms near
#print axioms far
#print axioms discard
#print axioms spectral_split
#print axioms perturb
end WilsonContact
