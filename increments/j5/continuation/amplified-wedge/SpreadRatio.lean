import CubicSpread

/-! For larger ranges, the relative loss in the single-pencil
comparison is uniform. -/
noncomputable section
namespace Qutrit.Ranges

theorem spread_two {x : Spec} (ho : Antitone x) (h7 : 0 ≤ x 7) :
    spread x ≤ 2*(x 0-x 7)^2 := by
  have h1 : 0 ≤ x 3-x 4 := sub_nonneg.mpr (ho (by decide))
  have h2 : x 3-x 4 ≤ x 1-x 6 := sub_le_sub (ho (by decide)) (ho (by decide))
  have h3 : x 1-x 6 ≤ x 0-x 7 := sub_le_sub (ho (by decide)) (ho (by decide))
  have hh := nested_loss ho h7
  unfold spans at hh
  linarith only [hh,pow_le_pow_left₀ h1 (h2.trans h3) 2,pow_le_pow_left₀ (h1.trans h2) h3 2]

theorem ratio_payment {x : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/96)
    (hu : 32*c*average x ≤ 9*(x 0-x 7)) :
    (1+c)*spread x ≤ 4*average x*x 8 := by
  have h7 := h8.trans (ho (by decide : (7 : Fin 9) ≤ 8))
  have h5 := h7.trans (ho (by decide : (5 : Fin 9) ≤ 7))
  have ht := add_nonneg (h5.trans (ho (by decide : (3 : Fin 9) ≤ 5))) h5
  rcases ht.eq_or_lt with hh|hh
  · have hz := no_mass ho h8 hp hh.symm
    simp [hz,spread,average,firstSum]
  have h1 : 0 ≤ x 3-x 4 := sub_nonneg.mpr (ho (by decide))
  have h2 : x 3-x 4 ≤ x 0-x 7 := sub_le_sub (ho (by decide)) (ho (by decide))
  have h₀ : x 3+x 5 ≤ 12*x 7 := by
    linarith only [lower_eighth ho h8 hp,ho (by decide : (0 : Fin 9) ≤ 3),
      ho (by decide : (0 : Fin 9) ≤ 5)]
  have h₁ : 2*c*(x 3+x 5) ≤ x 7/4 := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hc' hh.le]
  have h₂ : 2*c*(x 3+x 5) ≤ 3/2*(x 0-x 7) := by
    linarith only [hu,mul_le_mul_of_nonneg_left (mean_side ho h7) hc]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (pow_le_pow_left₀ h1 h2 2))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x 3-x 4))
  apply le_of_mul_le_mul_left _ hh
  linear_combination refined_spread ho h8 hp + h₃ + h₄ +
    mul_le_mul_of_nonneg_left (spread_two ho h7) (mul_nonneg hc hh.le)

#print axioms spread_two
#print axioms ratio_payment
end Qutrit.Ranges
