import EndpointRate

noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Reflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E →ₗ[ℝ] E
  inv : ∀ x, f (f x) = x
  symm : ∀ x y, ⟪f x,y⟫ = ⟪x,f y⟫

def negPart (R : Reflection E) : Projector E where
  f := (1/2 : ℝ) • (LinearMap.id - R.f)
  idem := by
    intro x
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,R.inv]
    module
  symm := by
    intro x y
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left,inner_sub_right,R.symm]

theorem negative_energy (R : Reflection E) (y : E) :
    2 * en ((negPart R).f y) = en y - ⟪y,R.f y⟫ := by
  change 2 * en ((1/2 : ℝ) • (y - R.f y)) = _
  have e : en (R.f y) = en y := by rw [en,en,R.symm,R.inv]
  rw [scale,diff,e]
  ring

/-- The mixed-vector expression in the endpoint reflection identity. -/
def excess (R : Reflection E) (b : ℝ) (z : E) (c : ℝ) (y : E) :=
  - ⟪y,b • y - R.f y⟫ + 4 * ⟪y,z⟫ - c

theorem to_score (R : Reflection E) (b : ℝ) (z : E) (c : ℝ) (y : E) :
    excess R b z c y = score (negPart R) b z c y := by
  rw [excess,score,negative_energy,inner_sub_right,real_inner_smul_right,en]
  ring

theorem integer_tests (P : Projector E) (R : Reflection E) {b : ℝ} (hb : 1 < b)
    (z : E) (c : ℝ) :
    (∀ y, P.f y = y → excess R b z c y ≤ 0) ↔
      ∀ n, lowerAt P (negPart R) b z c (start (negPart R) b z) n ≤ 0 := by
  simp only [to_score]
  exact criterion P (negPart R) b z c hb (closed_start _ _ _)

theorem three_steps (P : Projector E) (R : Reflection E) {b : ℝ} (z : E) (c N W w : ℝ)
    (h : 2598/1000 ≤ b) (hu : b ≤ 26/10) (hN : 0 < N) (hz : en z ≤ N)
    {y : E} (hy : P.f y = y) (he : 8*N*(W-w) = excess R b z c y)
    (hl : lowerAt P (negPart R) b z c (start (negPart R) b z) 3 ≤ 0) :
    W-w ≤ 39/1000000 := by
  rw [to_score] at he
  have hm := score_margin P (negPart R) b z c N W w h hu 3 hN hz hy he hl
  have h₁ : 2 * b * b - 1 ≥ 12499/1000 := by nlinarith
  have h₂ : 62.1 ≤ cheb b 3 := by
    norm_num [cheb]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ b)]
  by_contra! a
  have h₃ : (621/10)^2 ≤ cheb b 3 ^ 2 := by nlinarith
  linarith only [hm,mul_lt_mul_of_pos_left a (show 0 < (621/10:ℝ)^2 by norm_num),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ W-w by linarith)]

end Clone2.Bounds
