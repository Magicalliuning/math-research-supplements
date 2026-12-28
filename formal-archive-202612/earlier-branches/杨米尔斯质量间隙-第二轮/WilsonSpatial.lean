import Mathlib

namespace WilsonSpatial
open MeasureTheory

/-- In a fixed signed longitudinal direction, the larger null coordinate
is A and the smaller one is B. The two factors below are exp(s) and
exp(-s). The forward interval starts at s = log 2. -/
theorem forward_range (A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBA : B ≤ A) (ht : 2 ≤ t) (hu : A*t ≤ 1) :
    A*t/2 ≤ (A*t+B/t)/2 ∧ (A*t+B/t)/2 ≤ A*t ∧
    3*(A*t)/8 ≤ (A*t-B/t)/2 ∧ (A*t-B/t)/2 ≤ 1 := by
  have ht' : 0 < t := by linarith
  have hb0 : 0 ≤ B/t := div_nonneg hB ht'.le
  have hq : B/t ≤ A*t/4 := by
    rw [div_le_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_left (show 4 ≤ t*t by nlinarith) hA,hBA]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The oscillation cannot concentrate when a shift by π changes
the momentum density by at most a fixed multiplicative factor. -/
theorem flip_pair (d n r : ℝ) (hr : 0 ≤ r) (hn : r*(2*d-n) ≤ n) :
    2*r/(1+r)*d ≤ n := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- At the critical exponential boost weight a=2, the growth of
the denominator costs exactly a factor log(1/A) in this comparison. -/
theorem critical_ratio {A c C D N : ℝ} (hA : 0 < A) (hsmall : A < 1)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hd : c*A^2*Real.log (1/A) ≤ D) (hn : N ≤ C*A^2) :
    N / D ≤ C / (c*Real.log (1/A)) := by
  have hl := Real.log_pos (show 1 < 1/A by rw [one_lt_div hA]; exact hsmall)
  have hD := lt_of_lt_of_le (by positivity) hd
  rw [div_le_div_iff₀ hD (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd hC, mul_le_mul_of_nonneg_right hn
    (show 0 ≤ c*Real.log (1/A) by positivity)]

/-- Squared longitudinal momentum under the normalized heat law.
The inequality is a consequence of the integrated boost identity. -/
theorem spatial_cap {t y e a : ℝ} (ht : 0 < t)
    (h : t*y^2 ≤ e+a*y) :
    t*y^2 ≤ 2*e + a^2/t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith only [mul_le_mul_of_nonneg_left h ht.le, sq_nonneg (t*y-a)]

/-- On a common positive interval the thermally filtered spatial ratio
inherits a pointwise multiplicative lower bound. -/
theorem integrate_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D N : α → ℝ} (hD : Integrable D μ) (hN : Integrable N μ) (c : ℝ)
    (h : ∀ᵐ p ∂μ, c * D p ≤ N p) : c * (∫ p, D p ∂μ) ≤ ∫ p, N p ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (hD.const_mul _) hN h

end WilsonSpatial

#print axioms WilsonSpatial.forward_range
#print axioms WilsonSpatial.flip_pair
#print axioms WilsonSpatial.critical_ratio
#print axioms WilsonSpatial.spatial_cap
#print axioms WilsonSpatial.integrate_comparison
