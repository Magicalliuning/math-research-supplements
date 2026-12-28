import Mathlib

/-! Local algebra for scale-wise prediction. The operator-valued Fourier argument,
Wilson coordinate estimates and limiting statements are written proofs. -/
namespace ScalePredictor

theorem ridge_cost (f z u : ℝ) :
    (1 + z^2) * ((f - z*u)^2 + u^2) = f^2 + ((1+z^2)*u-z*f)^2 := by
  ring

theorem ridge_minimizer (f z : ℝ) :
    (f-z*(z*f/(1+z^2)))^2 + (z*f/(1+z^2))^2 = f^2 / (1+z^2) := by
  have h : 0 < 1+z^2 := by positivity
  field_simp
  ring

theorem product_projection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : V →ₗ[ℝ] V) (hp : ∀ x, p (p x) = p x)
    (hq : ∀ x, q (q x) = q x) (hc : ∀ x, q (p x) = p (q x))
    (x : V) :
    let d := fun y => p y + q y - p (q y)
    d (d x) = d x := by
  dsimp
  simp only [map_add, map_sub, hc, hp, hq]
  abel

/-- Twice the common part of two commuting orthogonal projections is dominated
by their sum. The assumptions apply to their quadratic forms. -/
theorem half_bound {a b c : ℝ} (h₁ : c ≤ a) (h₂ : c ≤ b) :
    c ≤ (a+b)/2 := by linarith

/-- Degree three telescoping for maps between the two coefficient spaces. -/
theorem cube_error {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] (A : V →ₗ[ℝ] V)
    (B : U →ₗ[ℝ] U) (W : U →ₗ[ℝ] V) (x : U) :
    A (A (A (W x))) - W (B (B (B x))) =
      A (A (A (W x) - W (B x))) +
      A (A (W (B x)) - W (B (B x))) +
      (A (W (B (B x))) - W (B (B (B x)))) := by
  simp only [map_sub]
  abel

/-- If the local and global tests have bounded error at the bare scale and
both dominate that scale, their norms are comparable in both directions. -/
theorem absorb_bare {x y e d c : ℝ} (hd : 0 ≤ d)
    (hx : e ≤ c*x) (hy : e ≤ c*y) (h : |x-y| ≤ d*e) :
    x ≤ (1+d*c)*y ∧ y ≤ (1+d*c)*x := by
  obtain ⟨hu,hv⟩ := abs_le.mp h
  constructor
  · linarith [mul_le_mul_of_nonneg_left hy hd]
  · linarith [mul_le_mul_of_nonneg_left hx hd]

end ScalePredictor
#print axioms ScalePredictor.ridge_cost
#print axioms ScalePredictor.ridge_minimizer
#print axioms ScalePredictor.product_projection
#print axioms ScalePredictor.half_bound
#print axioms ScalePredictor.cube_error
#print axioms ScalePredictor.absorb_bare
