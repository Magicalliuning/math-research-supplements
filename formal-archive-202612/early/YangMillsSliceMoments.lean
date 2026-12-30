import YangMillsElectricDegrees
import Mathlib

namespace YangMillsSliceMoments
open MeasureTheory YangMillsWilsonTaylor
noncomputable section

/-- Uniform relative approximation of the Wilson faces that meet the
hidden links, with no volume multiplier from untouched faces. -/
theorem supported_loss {I : Type*} (faces : Finset I) (x : I → ℝ) (K : ℕ)
    {β t : ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2*β) (ht : 1 ≤ t) :
    1-(∏ i∈faces, keep K (x i)) ≤
      (faces.card:ℝ)*(Real.exp ((t-1)*(2*β))/t^K) := by
  have cap : ∀ i, 0 ≤ keep K (x i) ∧ keep K (x i) ≤ 1 := by
    intro i
    have h := keep_bounds K (hx i).1 (hx i).2
    exact ⟨h.1,h.2.1⟩
  apply (product_loss faces _ cap).trans
  have each (i : I) := YangMillsElectricDegrees.poisson_price K (hx i).1 ht
  calc
    _ ≤ ∑ _i∈faces, Real.exp ((t-1)*(2*β))/t^K := by
      apply Finset.sum_le_sum
      intro i hi
      exact (each i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hx i).2 (sub_nonneg.mpr ht))) (pow_nonneg (zero_le_one.trans ht) _))
    _ = _ := by simp

/-- The normalized conditional law is mu. A zero Haar moment of the
approximating density is the cancellation of keep*f under mu. -/
theorem hidden_reading {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (q : X → ℝ) {ε : ℝ} (hi : Integrable f μ)
    (ih : Integrable (fun x => (q x:ℂ)*f x) μ)
    (cancel : (∫ x, (q x:ℂ)*f x ∂μ)=0)
    (keep : ∀ᵐ x ∂μ, |1-q x| ≤ ε) :
    ‖∫ x,f x ∂μ‖ ≤ ε*(∫ x,‖f x‖ ∂μ) := by
  have bd := integral_mono_ae (hi.sub ih).norm (hi.norm.const_mul ε)
    (keep.mono fun x hx => by
      change ‖f x-(q x:ℂ)*f x‖ ≤ ε*‖f x‖
      rw [show f x-(q x:ℂ)*f x = ((1-q x:ℝ):ℂ)*f x by push_cast; ring,
        norm_mul, Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have h := (norm_integral_le_integral_norm (μ:=μ) (fun x => f x-(q x:ℂ)*f x)).trans bd
  simpa only [integral_sub hi ih,cancel,sub_zero,integral_const_mul] using h

end
end YangMillsSliceMoments
