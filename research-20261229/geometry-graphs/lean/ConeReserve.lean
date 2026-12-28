import ConeMeasure

/-! Quantitative reserve from one interior and two cone rows in the plane.
The functions U and B evaluate a common test on homothetic copies. -/
noncomputable section
open Set MeasureTheory
namespace ConeRows

lemma two_rim_mono (U B : ℝ → ℝ) (hc : Continuous U)
    (hp : ∀ r ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => t^2 * U t) (2*r*B r) r)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ U r + 2*B r) :
    MonotoneOn (fun r => r^3 * U r) (Icc 0 1) := by
  have diff (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => t^3 * U t) (r^2 * (U r+2*B r)) r := by
    have h := (hasDerivAt_id' r).mul (hp r hr)
    rw [show (fun t => t^3 * U t) =
      (fun t : ℝ => t)*(fun t => t^2 * U t) by funext t; rw [Pi.mul_apply]; ring,
      show r^2*(U r+2*B r) = 1*(r^2 * U r)+r*(2*r*B r) by ring]
    exact h
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (show Continuous (fun t => t^3 * U t) by fun_prop).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (diff x hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(diff x hx).deriv]
  exact mul_nonneg (sq_nonneg _) (ht x hx)

theorem Polar.two_rim {μ ν : Measure (E 2)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Polar μ ν) (f : Test 2)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ value μ f r + 2 * value ν f r) :
    MonotoneOn (fun r => r^3 * value μ f r) (Icc 0 1) := by
  refine two_rim_mono _ _ (value_cont μ f) ?_ ht
  intro r hr
  have hc : Continuous (fun t : ℝ => 2*t*value ν f t) :=
    (show Continuous (fun t : ℝ => 2*t) by fun_prop).mul (value_cont ν f)
  apply (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht'
  simpa using h f t (Ioo_subset_Icc_self ht')

theorem Polar.half_budget {μ ν : Measure (E 2)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Polar μ ν) (f : Test 2)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ value μ f r + 2 * value ν f r) :
    0 ≤ value μ f 1 ∧ value μ f 1 + 2 * value μ f (1/2) ≤ 17 * value μ f 1 := by
  have m := h.two_rim f ht
  have h₁ := m (left_mem_Icc.mpr (zero_le_one' ℝ)) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h₂ := m (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
    (right_mem_Icc.mpr zero_le_one) (by norm_num)
  norm_num at h₁ h₂
  exact ⟨h₁,by linarith⟩

#print axioms two_rim_mono
#print axioms Polar.half_budget
end ConeRows
