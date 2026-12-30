import Mathlib

namespace ShearBox
open Finset

/-- A finite nonnegative translation average tested against an odd vector. -/
theorem odd_average {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι)
    (hz : z ∈ s) (c r : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hr : ∀ i ∈ s, i ≠ z → r i ≤ 0) :
    ∑ i ∈ s, c i * r i ≤ c z * r z := by
  calc
    _ ≤ ∑ i ∈ s, if i = z then c z * r z else (0:ℝ) := by
      apply sum_le_sum
      intro i hi
      by_cases h : i = z
      · simp [h]
      · simpa [h] using mul_nonpos_of_nonneg_of_nonpos (hc i hi) (hr i hi h)
    _ = _ := by simp [hz]

theorem two_axes (g g₂ a b d : ℝ) (ha : 0 ≤ a)
    (hx : g ≤ a*g₂) (hy : g₂ ≤ b*d) :
    g ≤ a*b*d := by
  exact hx.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hy ha)

theorem weighted_test (p g b h : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : p^2 ≤ g*h) (hg : g ≤ b*p) :
    p ≤ b*h := by
  rcases hp.eq_or_lt with h₀|h₀
  · exact h₀.symm.le.trans (mul_nonneg hb hh)
  · apply le_of_mul_le_mul_left _ h₀
    nlinarith [mul_le_mul_of_nonneg_right hg hh]

theorem radial_moments (T k m e a b : ℝ) 
    (hk : 2 ≤ k) (hu : k ≤ 6) (hm : 0 ≤ m) (he : 0 ≤ e)
    (ha : 0 ≤ a) (h1 : T*a = k*m)
    (h2 : T^2*b = (k+2)*(k*e+a)) :
    T*a ≤ 6*m ∧ T^2*b ≤ 48*e+8*a := by
  constructor
  · nlinarith
  rw [h2]
  have hx := mul_le_mul_of_nonneg_right (show k+2 ≤ 8 by linarith)
    (show 0 ≤ k*e+a by nlinarith)
  nlinarith

theorem projected_limit (c m : ℝ) (hm : 0 < m)
    (hc : c * (4*Real.pi) * (4*Real.sqrt 3*m) ≤
      (4*Real.sqrt 3*m)^2 + 12*m*(4*Real.sqrt 3*m) + 48*m^2) :
    c*Real.pi ≤ (3+2*Real.sqrt 3)*m := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < 16 * Real.sqrt 3 * m by positivity)
  nlinarith only [hc, congrArg (fun t : ℝ => t*m^2) hs]

end ShearBox
#print axioms ShearBox.odd_average
#print axioms ShearBox.two_axes
#print axioms ShearBox.weighted_test
#print axioms ShearBox.radial_moments
#print axioms ShearBox.projected_limit
