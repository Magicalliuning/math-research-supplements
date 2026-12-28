import Mathlib

open MeasureTheory Set
namespace WilsonWindow

/-- For any finite spectral measure a lower exponential on the integrand
    bounds the actual mass of a low interval, including its zero atom. -/
theorem mass_from_laplace (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x)
    {n : ℝ} (hn : 0 ≤ n)
    (hl : ∀ x, 0 ≤ x → Real.exp (-(n*x)) ≤ f x) (u : ℝ) :
    μ.real (Icc 0 u) ≤ Real.exp (n*u) * ∫ x, f x ∂μ := by
  have hs : MeasurableSet (Icc (0:ℝ) u) := measurableSet_Icc
  have hh : (Icc 0 u).indicator (fun _ : ℝ => (1:ℝ)) ≤
      fun x => Real.exp (n*u) * f x := by
    intro x
    by_cases hx : x ∈ Icc 0 u
    · rw [indicator_of_mem hx]
      have h : Real.exp (-(n*u)) ≤ f x :=
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.2 hn))).trans
          (hl x hx.1)
      simpa only [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero (n*u))] using
        mul_le_mul_of_nonneg_left h (Real.exp_pos (n*u)).le
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (Real.exp_pos _).le (hnn x)
  have h := integral_mono ((integrable_const (1:ℝ)).indicator hs)
    (hf.const_mul (Real.exp (n*u))) hh
  rw [integral_indicator hs, setIntegral_const, integral_const_mul] at h
  simpa only [smul_eq_mul, mul_one] using h

/-- Integrate the singular weight on the intermediate part of the window,
    with no assumption that the spectrum avoids zero. -/
theorem middle_window (μ : Measure ℝ) [IsFiniteMeasure μ]
    (k : ℝ → ℝ) (hk : Integrable k μ) (J ε b C u : ℝ)
    (hJ : 0 < J) (he : 0 < ε) (hc : 0 ≤ C)
    (hsmall : μ.real (Icc 0 u) ≤ b * ε)
    (hbound : ∀ x ∈ Ioc (J*ε) u, k x ≤ C / x) :
    (∫ x in Ioc (J*ε) u, k x ∂μ) ≤ C * b / J := by
  have hj : 0 < J * ε := mul_pos hJ he
  have hle : ∀ x ∈ Ioc (J*ε) u, k x ≤ C / (J*ε) :=
    fun x hx => (hbound x hx).trans (div_le_div_of_nonneg_left hc hj hx.1.le)
  have hi := setIntegral_mono_on hk.integrableOn
    (integrable_const (μ := μ) (C / (J*ε))).integrableOn
    measurableSet_Ioc hle
  rw [setIntegral_const, smul_eq_mul] at hi
  have sub : Ioc (J*ε) u ⊆ Icc 0 u :=
    fun _ hx => ⟨(hj.trans hx.1).le, hx.2⟩
  calc
    _ ≤ _ := hi
    _ ≤ b * ε * (C / (J*ε)) :=
      mul_le_mul_of_nonneg_right ((measureReal_mono sub).trans hsmall) (by positivity)
    _ = _ := by field_simp

end WilsonWindow

#print axioms WilsonWindow.mass_from_laplace
#print axioms WilsonWindow.middle_window
