import ResidualSweep

/-! A lower obstruction for the elementary scalar relaxation.
It does not supply a counterexample operator. All constants are exact. -/
noncomputable section
namespace Qutrit.Residual

theorem tangent_reciprocal {t g : ℝ} (ht : 0 < t) (hg : 0 < g) :
    1/t - (g-t)/t^2 ≤ 1/g ∧ 1/t^2-2*(g-t)/t^3 ≤ 1/g^2 ∧
      t^3+3*t^2*(g-t) ≤ g^3 := by
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [sq_nonneg (g-t)]
  · field_simp
    linarith only [mul_nonneg (sq_nonneg (g-t)) (show 0 ≤ 2*g+t by positivity)]
  · linarith only [mul_nonneg (sq_nonneg (g-t)) (show 0 ≤ g+2*t by positivity)]

set_option maxHeartbeats 800000 in
theorem test_floor {g : ℝ} (hg : 0 < g) :
    2*3.9195897 < pay g 0.40187 0.59813 := by
  obtain ⟨h₁,h₂,h₃⟩ := tangent_reciprocal (by norm_num : (0:ℝ) < 0.55957) hg
  unfold pay
  have h₄ : (0:ℝ) <
      261247069480690754570636519952441 / 1752117665524930000000000000000000000000 :=
    by positivity
  linear_combination (2*0.40187*0.59813)*h₁ + (0.59813^2)*h₂ +
    (2*0.40187*0.59813)*h₃ +
    (235744923365386423486214103267 / 175211766552493000000000000000) *
      sq_nonneg (g-0.55957) +
    (220457898187869413269927396733 / 175211766552493000000000000000) *
      sq_nonneg (g-0.55960) + h₄

theorem model_floor {g k : ℝ} (hg : 0 < g) (h₂ : g^2 ≤ 2) (h : ModelBound g k) :
    3.9195897 < k := by
  have hh := (pay_iff hg k).mp ((model_iff hg h₂ k).mp h)
    0.40187 0.59813 (by norm_num) (by norm_num)
  linarith only [test_floor hg,hh]

theorem model_near : ModelBound 0.55957 3.9195898 := by
  rw [upper_iff (g:=0.55957) (by norm_num) (by norm_num)]
  norm_num [alpha,beta,gamma]

theorem no_368 {g : ℝ} (hg : 0 < g) (h₂ : g^2 ≤ 2) : ¬ ModelBound g 3.68 := by
  intro h
  linarith only [model_floor hg h₂ h]

#print axioms tangent_reciprocal
#print axioms test_floor
#print axioms model_floor
#print axioms model_near
#print axioms no_368
end Qutrit.Residual
