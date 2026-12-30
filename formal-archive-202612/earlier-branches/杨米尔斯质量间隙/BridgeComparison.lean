import Mathlib

namespace BridgeComparison

/-- A one-way bridge insertion contradicts the proposed relative far-loss bound. -/
theorem reverse_obstruction {v u w r η : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (hr : r < 1) (hw : w = r*u) (hη : η ≤ 1) :
    η*(v-u) < v-w := by
  nlinarith only [hw, mul_pos (sub_pos.mpr hr) hu,
    mul_nonneg (sub_nonneg.mpr hη) (sub_nonneg.mpr hv)]

/-- The obstruction persists for a mixture with nonzero forward component. -/
theorem two_orientations {r a b : ℝ} (hr : r < 1) (hb : b < a) :
    r*a+b < a+r*b := by
  nlinarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hb)]

/-- Move only the near wall. Pay the far-wall term once by centering. -/
theorem fixed_far_iteration (v : ℕ → ℝ) (e q : ℝ) (hq : 0 ≤ q)
    (n : ℕ) (step : ∀ k < n, v (k+1)-e ≤ q*(v k-e)) :
    v n-e ≤ q^n*(v 0-e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => step k (by omega))
    rw [pow_succ', mul_assoc]
    exact (step n (by omega)).trans (mul_le_mul_of_nonneg_left h hq)

/-- Endpoint control of reverse spectral leakage, in units of the
reflected, time-reversed block. Here y is the reverse eigenvalue ratio. -/
theorem reverse_leakage (y q : ℝ) (n : ℕ) :
    y^n*(1-y)^2*(1-q*y) ≤ (y^n*(1-y)^2)*(1-q) + q*(y^n*(1-y)^3) := by
  apply le_of_eq
  ring

/-- Convex information increments between two moving cuts. -/
theorem far_difference {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (I : ℝ)
    (bound : ∀ i ∈ s, I ≤ b i - a i) :
    (s.card : ℝ)*I ≤ (∑ i ∈ s, b i) - ∑ i ∈ s, a i := by
  rw [← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_sum bound

end BridgeComparison

#print axioms BridgeComparison.reverse_obstruction
#print axioms BridgeComparison.two_orientations
#print axioms BridgeComparison.fixed_far_iteration
#print axioms BridgeComparison.reverse_leakage
#print axioms BridgeComparison.far_difference
