import Mathlib

namespace YangMillsRGRectangle

/-- The scalar remainder bound alone permits failure of the proposed
contraction in every product neighborhood, even with g>0 and K=g. -/
theorem remainder_counterexample {β c₂ c₃ ε δ : ℝ}
    (hb : 0 < β) (h₂ : 0 ≤ c₂) (h₃ : 0 < c₃) (he : 0 < ε) (hd : 0 < δ) :
    ∃ g K R : ℝ, 0 < g ∧ g < ε ∧ 0 < K ∧ K < δ ∧
      |R| ≤ c₂*g^5+c₃*g*K+c₃*K^2 ∧ g*(1-β*g^2/2) < |g-β*g^3+R| := by
  obtain ⟨g,hg,h⟩ := exists_between (lt_min (lt_min he hd) (div_pos h₃ hb))
  have hgε := h.trans_le ((min_le_left ..).trans (min_le_left ε δ))
  have hgδ := h.trans_le ((min_le_left ..).trans (min_le_right ε δ))
  have small := (lt_div_iff₀ hb).mp (h.trans_le (min_le_right ..))
  refine ⟨g,g,c₃*g^2,hg,hgε,hg,hgδ,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg h₂ (pow_nonneg hg.le 5),mul_nonneg h₃.le (sq_nonneg g)]
  · apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith [mul_lt_mul_of_pos_right small (sq_pos_of_pos hg),mul_pos h₃ (sq_pos_of_pos hg)]

/-- A scale-dependent wedge gives the missing order in g for the one-step bound. -/
theorem wedge_bound {β c₂ c₃ κ ε g K R : ℝ} (hg : 0 ≤ g) (he : g ≤ ε)
    (hk : 0 ≤ K) (hw : K ≤ κ*g^2) (hκ : 0 ≤ κ) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (budget : c₂*ε^2+c₃*κ+c₃*κ^2*ε ≤ β/2)
    (rem : |R| ≤ c₂*g^5+c₃*g*K+c₃*K^2) : |R| ≤ β*g^3/2 := by
  have a : c₂*g^5 ≤ c₂*ε^2*g^3 := by
    calc
      _ = c₂*g^2*g^3 := by ring
      _ ≤ _ := by gcongr
  have b := mul_le_mul_of_nonneg_left hw (mul_nonneg h₃ hg)
  have d := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hk (mul_nonneg hκ (sq_nonneg g))).mpr hw) h₃
  have e := mul_le_mul_of_nonneg_right he (show 0 ≤ c₃*κ^2*g^3 by positivity)
  have f := mul_le_mul_of_nonneg_right budget (pow_nonneg hg 3)
  nlinarith

/-- A whole curve of fixed scalar trajectories obeys both one-step
estimates at the threshold c₁ c₃ = (1-θ)β. A quadratic wedge by itself
therefore does not suffice to force contraction even along an orbit. -/
theorem fixed_curve {β c₃ θ g : ℝ} (hb : 0 < β) (hc : 0 < c₃) (hg : 0 < g) :
    let K := β/c₃*g^2
    let R := c₃*g*K
    let c₁ := (1-θ)*β/c₃
    0 < K ∧ |R| ≤ c₃*g*K+c₃*K^2 ∧ θ*K+c₁*g^2 = K ∧
      g-β*g^3+R=g ∧ g*(1-β*g^2/2) < g := by
  dsimp only
  have hp : 0 < β/c₃*g^2 := by positivity
  refine ⟨hp,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (by positivity)
  · ring
  · field_simp; ring
  · nlinarith [mul_pos hb (pow_pos hg 3)]

end YangMillsRGRectangle
