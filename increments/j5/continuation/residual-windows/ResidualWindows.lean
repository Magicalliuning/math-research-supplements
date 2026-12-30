import ResidualSweep

/-! Rational endpoints for several elementary comparison thresholds.
Values outside these windows obstruct the relaxed scalar proof only.
They do not refute an operator estimate with additional inputs. -/
noncomputable section
namespace Qutrit.Residual

theorem band493 {g : ℝ} (h₀ : 0.42 ≤ g) (h₁ : g ≤ 0.815) :
    ModelBound g 4.93 := by
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ g) h₁ 2
  apply endpoint_bound (by norm_num) h₀ h₁ (by linarith only [h₂])
    <;> norm_num [cap,Safe,alpha,beta,gamma]

theorem band445 {g : ℝ} (h₀ : 0.462 ≤ g) (h₁ : g ≤ 0.723) :
    ModelBound g 4.45 := by
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ g) h₁ 2
  apply endpoint_bound (by norm_num) h₀ h₁ (by linarith only [h₂])
    <;> norm_num [cap,Safe,alpha,beta,gamma]

theorem band402 {g : ℝ} (h₀ : 0.516 ≤ g) (h₁ : g ≤ 0.618) :
    ModelBound g 4.02 := by
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ g) h₁ 2
  apply endpoint_bound (by norm_num) h₀ h₁ (by linarith only [h₂])
    <;> norm_num [cap,Safe,alpha,beta,gamma]

theorem band870 {g : ℝ} (h₀ : 0.274 ≤ g) (h₂ : g^2 ≤ 2) :
    ModelBound g (87/10) := by
  have h₁ : g ≤ 1.41422 := by nlinarith only [h₂]
  apply endpoint_bound (by norm_num) h₀ h₁ h₂
    <;> norm_num [cap,Safe,alpha,beta,gamma]

theorem band_full {g : ℝ} (h₀ : 1/4 ≤ g) (h₂ : g^2 ≤ 2) :
    ModelBound g (321/32) := by
  have h₁ : g ≤ 1.41422 := by nlinarith only [h₂]
  apply endpoint_bound (by norm_num) h₀ h₁ h₂
    <;> norm_num [cap,Safe,alpha,beta,gamma]

theorem best_full (k : ℝ) :
    (∀ g : ℝ, 1/4 ≤ g → g^2 ≤ 2 → ModelBound g k) ↔ 321/32 ≤ k := by
  constructor
  · intro h
    have hh := (model_iff (by norm_num : (0:ℝ) < 1/4) (by norm_num) k).mp
      (h (1/4) le_rfl (by norm_num))
    have ha := hh.1
    unfold alpha at ha
    linarith only [ha]
  · intro hk g hlo hi b c s u y j D K ha
    exact (band_full hlo hi b c s u y j D K ha).trans
      (mul_le_mul_of_nonneg_right hk (sq_nonneg (b+c)))

theorem neighboring_points :
    ¬ ModelBound 0.419 4.93 ∧ ¬ ModelBound 0.816 4.93 ∧
    ¬ ModelBound 0.461 4.45 ∧ ¬ ModelBound 0.724 4.45 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [upper_iff (g:=0.419) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=0.816) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=0.461) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=0.724) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]

theorem neighboring_small :
    ¬ ModelBound 0.515 4.02 ∧ ¬ ModelBound 0.619 4.02 ∧
    ¬ ModelBound 0.273 8.7 ∧ ¬ ModelBound 1.4142 8.699 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [upper_iff (g:=0.515) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=0.619) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=0.273) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]
  · rw [upper_iff (g:=1.4142) (by norm_num) (by norm_num)]
    norm_num [alpha,beta,gamma]

#print axioms neighboring_small
#print axioms band493
#print axioms band445
#print axioms band402
#print axioms band870
#print axioms band_full
#print axioms best_full
#print axioms neighboring_points
end Qutrit.Residual
