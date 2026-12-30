import Mathlib

namespace Shorting
open scoped RealInnerProductSpace

/-- A whitened Schur test, without requiring the second Schur block to be invertible. -/
theorem shifted {E F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (U : F →ₗ[ℝ] E)
    (adj : ∀ x z, ⟪L x,z⟫ = ⟪x,U z⟫) (k : Y → E) (V : Y → F) (C : Y → ℝ) :
    (∀ x y, ‖L x + V y‖^2 ≤ ‖x+k y‖^2 + C y) ↔
    (∀ y z, ‖U z‖^2 + 2*⟪V y - L (k y), z⟫ ≤ C y + ‖z‖^2) := by
  constructor
  · intro h y z
    specialize h (U z - k y) y
    rw [sub_add_cancel] at h
    have w := norm_sub_sq_real (L (U z - k y) + V y) z
    have p := sq_nonneg ‖L (U z - k y) + V y - z‖
    rw [inner_add_left, adj, inner_sub_left, real_inner_self_eq_norm_sq] at w
    rw [inner_sub_left, adj]
    linarith only [h,w,p]
  · intro h x y
    let z := L x + V y
    specialize h y z
    have e : ‖z‖^2 = ⟪x,U z⟫ + ⟪V y,z⟫ := by
      rw [← adj, ← inner_add_left]
      exact (real_inner_self_eq_norm_sq z).symm
    have w := sq_nonneg ‖x + k y - U z‖
    rw [norm_sub_sq_real, inner_add_left] at w
    rw [inner_sub_left, adj] at h
    change ‖z‖^2 ≤ _
    linarith only [h,w,e]

/-- A null direction of the gain-side quadratic form must annihilate the cross term. -/
theorem null_cross (B C : ℝ) (h : ∀ t : ℝ, 2*t*B ≤ C) : B = 0 := by
  by_contra hb
  have p : 2 * ((C+1)/(2*B)) * B = C+1 := by field_simp
  linarith only [h ((C+1)/(2*B)),p]

/-- Fill two missing settings by a common scalar multiple of one input. -/
theorem complementary_gap (R h c s g : ℝ)
    (hs : 0 < s-1) (hp : 0 < s-1-h*c^2)
    (hc : 0 ≤ h*c) (test : ∀ t : ℝ, 0 ≤ t → h*((1+c*t)*g)^2 - (s-1)*t^2*g^2 ≤ R) :
    h*c^2/(s-1)*R ≤ R - h*g^2 := by
  let t := h*c/(s-1-h*c^2)
  have v : h*((1+c*t)*g)^2 - (s-1)*t^2*g^2 = h*(s-1)*g^2/(s-1-h*c^2) := by
    dsimp [t]
    field_simp
    ring
  have e := test t (div_nonneg hc hp.le)
  rw [v, div_le_iff₀ hp] at e
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith only [e]

theorem high_mean (c n : ℝ) (hn : 3 ≤ n) (hc : 0 ≤ c) :
    2/9 ≤ (1+c^2+2*c*(1-4/n))/4 := by
  have hn' : 4/n ≤ (4/3:ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < n)]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left hn' hc, sq_nonneg (c-1/3)]

/-- Energy of the two orthogonal pairs when the external outputs at 0 and 2 cancel. -/
theorem pair_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x+y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith only [h]

#print axioms pair_energy
#print axioms shifted
#print axioms null_cross
#print axioms complementary_gap
#print axioms high_mean
end Shorting
