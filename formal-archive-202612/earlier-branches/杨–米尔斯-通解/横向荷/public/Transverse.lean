import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A bound for sums of dilated charge multipliers on an arbitrary spectral
measure. The hypotheses include the inverse moment and pointwise envelope. -/
open MeasureTheory Finset
namespace Transverse

private theorem kernel (x : ℝ) (hx : 0 ≤ x) :
    x^4 / (1+x)^6 ≤ 2 * ((1+x)⁻¹ - (1+2*x)⁻¹) := by
  have ha : 0 < 1+x := by positivity
  have hb : 0 < 1+2*x := by positivity
  field_simp
  have hp : 0 ≤ 2*x + 10*x^2 + 20*x^3 + 19*x^4 + 8*x^5 + 2*x^6 := by positivity
  nlinarith

/-- Uniform in the number of scales and all complex weights of modulus at most one. -/
theorem dyadicBound {E R C : ℝ} (hE : 0 < E) (hR : 0 < R) (hC : 0 ≤ C)
    (q : ℕ → ℂ)
    (hq : ∀ j : ℕ, ‖q j‖ ≤ C * E⁻¹^4 *
      ((R*2^j*E)^4 / (1+R*2^j*E)^6))
    (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1) (N : ℕ) :
    ‖∑ j ∈ range N, a j * q j‖ ≤ 2*C*E⁻¹^4 := by
  let b (j : ℕ) := (1+R*2^j*E)⁻¹
  have hb (j : ℕ) : 0 ≤ b j := by unfold b; positivity
  have hz : b 0 ≤ 1 := by
    unfold b
    apply inv_le_one_of_one_le₀
    simp [mul_pos hR hE |>.le]
  calc
    _ ≤ ∑ j ∈ range N, ‖a j * q j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range N, 2*C*E⁻¹^4 * (b j - b (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans ((hq j).trans ?_)
      have h := mul_le_mul_of_nonneg_left
        (kernel (R*2^j*E) (by positivity)) (show 0 ≤ C * E⁻¹^4 by positivity)
      refine h.trans (le_of_eq ?_)
      unfold b
      rw [pow_succ (2:ℝ) j, show R * (2^j*2)*E = 2*(R*2^j*E) by ring]
      ring
    _ = 2*C*E⁻¹^4 * (b 0 - b N) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [hb N])

/-- Integrating the bound gives variance O(N⁻²) after averaging N charges.
The summed integrand is explicitly required to be integrable. -/
theorem variance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : X → ℝ) (hE : ∀ᵐ x ∂μ, 0 < E x)
    (hi : Integrable (fun x => (E x)⁻¹ ^ 8) μ)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (q : ℕ → X → ℂ)
    (hq : ∀ᵐ x ∂μ, ∀ j : ℕ, ‖q j x‖ ≤ C * (E x)⁻¹^4 *
      ((R*2^j*E x)^4 / (1+R*2^j*E x)^6))
    (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1) (N : ℕ) (hN : 0 < N)
    (hint : Integrable (fun x => (‖∑ j ∈ range N, a j * q j x‖ / (N:ℝ))^2) μ) :
    (∫ x, (‖∑ j ∈ range N, a j * q j x‖ / (N:ℝ))^2 ∂μ)
      ≤ (2*C/(N:ℝ))^2 * ∫ x, (E x)⁻¹^8 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae hint (hi.const_mul _) ?_
  filter_upwards [hE,hq] with x hx hqx
  have h := div_le_div_of_nonneg_right
    (dyadicBound hx hR hC (fun j => q j x) hqx a ha N) (show 0 ≤ (N:ℝ) by positivity)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (le_of_eq (by ring))

/-- One-shell primitive behind the sharp sum rule. The two differential
identities are consequences of the massive radial equation, assumed here. -/
theorem primitive {t x w v : ℝ} {X W V : ℝ → ℝ}
    (hx : HasDerivAt X x t) (hw : HasDerivAt W w t) (hv : HasDerivAt V v t)
    (h₁ : t*w = -2*X t - 4*W t) (h₂ : t*v = -(2/3)*W t - 6*V t) :
    HasDerivAt (fun r => r^6 * (X r + 7/2*W r + 27/2*V r))
      (-(t^5 * (X t + 2*W t - t*x))) t := by
  have h := (hasDerivAt_pow 6 t).mul
    ((hx.add (hw.const_mul (7/2))).add (hv.const_mul (27/2)))
  have he : -(t^5 * (X t + 2*W t - t*x)) =
      6*t^5*(X t + 7/2*W t + 27/2*V t) + t^6*(x + 7/2*w + 27/2*v) := by
    linear_combination -(7/2)*t^5*h₁ - (27/2)*t^5*h₂
  rw [he]
  simp only [Nat.cast_ofNat, Nat.reduceSub] at h
  exact h

#print axioms Transverse.primitive
#print axioms Transverse.dyadicBound
#print axioms Transverse.variance
end Transverse
