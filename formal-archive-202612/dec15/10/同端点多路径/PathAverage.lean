import Mathlib

/-! Finite Hilbert space and scalar checks for the path average note.
The analytic and Wilson-measure steps are not postulated. -/
namespace PathAverage
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem disjoint_blocks (D J : E →ₗ[ℝ] E) (f g : E)
    (hs : ∀ u v, ⟪D u, v⟫ = ⟪u, D v⟫)
    (hc : ∀ u, D (J u) = J (D u)) (h : D g = 0) :
    ⟪D f, J g⟫ = 0 := by
  rw [hs, hc, h, map_zero, inner_zero_right]

theorem private_variance {I : Type*} [Fintype I] (v : I → E) (a : I → ℝ)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i, a i • v i‖^2 = ∑ i, a i ^ 2 * ‖v i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ h
    simp [real_inner_smul_left, real_inner_smul_right, ho j i h]
  · simp

theorem tilted_form (a b : E) (x y : ℝ) (h : x*y = 1) :
    ⟪a + y • b, a + x • b⟫ =
      ‖a + b‖^2 + (x+y-2) * ⟪a,b⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm b a]
  linear_combination ⟪b,b⟫ * h

theorem mixed_lower (a b : E) :
    -‖a+b‖^2 - 3*‖b‖^2 ≤ 2*⟪a,b⟫ := by
  have h := sq_nonneg ‖a + (2:ℝ) • b‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [norm_add_sq_real]
  linarith

theorem tilted_absorption {b n c r d a : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hbad : -(1+3*c)*b ≤ d) (hsize : r*(1+3*c) ≤ 1/2)
    (hnum : a*n ≤ b/2) : a*n ≤ b+r*d := by
  linarith [mul_le_mul_of_nonneg_left hbad hr, mul_le_mul_of_nonneg_right hsize hb]

theorem double_contrast (f : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (x y : ℝ) :
    let g := fun s t => f s t + p s + q t
    g x y - g x (-y) - g (-x) y + g (-x) (-y) =
    f x y - f x (-y) - f (-x) y + f (-x) (-y) := by
  dsimp
  ring

end PathAverage
#print axioms PathAverage.disjoint_blocks
#print axioms PathAverage.private_variance
#print axioms PathAverage.tilted_form
#print axioms PathAverage.mixed_lower
#print axioms PathAverage.tilted_absorption
#print axioms PathAverage.double_contrast
