import Mathlib

/-! Local checks for the short-prefix change of coordinates. -/
namespace A402459.RotationRank
open Finset

theorem linearPart {K : Type*} [Field K] (b t z w a a₀ q : K) (hb : b ≠ 0)
    (hq : q ≠ 0) :
    let h₀ := b*z-a₀/q
    let h := t*z-w-a/q
    h₀/b+a₀/(b*q) = z ∧
      t*(h₀/b)-h+(t*a₀-b*a)/(b*q) = w := by
  dsimp
  constructor <;> field_simp <;> ring

theorem transport {R : Type*} [CommRing R] (B b t s A u v : R)
    (hu : B*u = b*A) (hv : B*v = (t-s)*A) :
    B*(t*u-b*v) = b*s*A := by
  linear_combination t*hu - b*hv

theorem gradientStep {R ι : Type*} [CommRing R] (s : Finset ι)
    (B b A r : R) (c w t : ι → R) (hb : IsUnit b)
    (h : b*r + ∑ i ∈ s, c i * w i = 0)
    (hw : ∀ i ∈ s, B*w i = b*t i*A) :
    B*r + ∑ i ∈ s, c i * (t i*A) = 0 := by
  apply hb.mul_left_cancel
  rw [mul_zero, mul_add, mul_sum]
  have he : ∀ i ∈ s, b * (c i * (t i*A)) = B * (c i * w i) := by
    intro i hi
    linear_combination -c i * hw i hi
  rw [sum_congr rfl he, ← mul_sum]
  linear_combination B*h

theorem widthCost (S N D δ W : ℝ) (hN : 0 < N)
    (h : 0 ≤ N*S*D*δ - N*W) : W ≤ S*D*δ := by
  apply le_of_mul_le_mul_left _ hN
  linarith

theorem trueRotation (L u n H M R : ℕ)
    (hu : 3^u * 3^n = 3^L)
    (h : M = 3^n * H + R) :
    3^u*M + H = 3^u*R + H + 3^L*H := by
  rw [h, mul_add, ← mul_assoc, hu]
  ring

#print axioms linearPart
#print axioms transport
#print axioms gradientStep
#print axioms widthCost
#print axioms trueRotation
end A402459.RotationRank
