import Mathlib

namespace YangMillsSlicePrediction
noncomputable section

/-- Optimal two-sided linear interpolation for each spectral component
of a reversible positive time-one Markov operator in its stationary law. -/
theorem prediction_square {s : ℝ} (a : ℝ) :
    1-4*a*s+2*a^2*(1+s^2) =
      (1-s^2)/(1+s^2)+2*(1+s^2)*(a-s/(1+s^2))^2 := by
  have h : 1+s^2 ≠ 0 := by positivity
  field_simp
  ring

theorem optimal_prediction {s : ℝ} (a : ℝ) :
    (1-s^2)/(1+s^2) ≤ 1-4*a*s+2*a^2*(1+s^2) := by
  rw [prediction_square]
  exact le_add_of_nonneg_right (by positivity)

theorem physical_price {e : ℝ} (he : 0≤e) :
    (1-(Real.exp (-e))^2)/(1+(Real.exp (-e))^2) ≤ e := by
  have h : 1+(Real.exp (-e))^2 = Real.exp (-e)*(Real.exp e+Real.exp (-e)) := by
    rw [mul_add,←Real.exp_add,neg_add_cancel,Real.exp_zero]; ring
  have h' : 1-(Real.exp (-e))^2 = Real.exp (-e)*(Real.exp e-Real.exp (-e)) := by
    rw [mul_sub,←Real.exp_add,neg_add_cancel,Real.exp_zero]; ring
  rw [h',h,mul_div_mul_left _ _ (Real.exp_ne_zero _),←Real.tanh_eq]
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_iff₀ (Real.cosh_pos e)).mpr
  let F : ℝ → ℝ := fun x => x*Real.cosh x-Real.sinh x
  have der (x : ℝ) : HasDerivAt F (x*Real.sinh x) x := by
    have hd : HasDerivAt F (1*Real.cosh x + x*Real.sinh x - Real.cosh x) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert hd using 1
    ring
  have mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_iff_continuousAt.mpr fun x => (der x).continuousAt).continuousOn
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    · intro x hx
      have px : 0≤x := interior_subset hx
      rw [(der x).deriv]
      exact mul_nonneg px (Real.sinh_nonneg_iff.mpr px)
  have h₀ := mono (Set.mem_Ici.mpr (le_refl (0:ℝ))) he he
  simpa [F] using h₀

/-- Correct scale for a centered slice test with positive one-tick
conditional variance floor k/D. -/
theorem threshold {D k M q : ℝ} (hD : 0<D) (hM : 0≤M)
    (lower : k/D ≤ q) (upper : q ≤ (1-(Real.exp (-(M/D)))^2)/(1+(Real.exp (-(M/D)))^2)) :
    k ≤ M :=
  (div_le_div_iff_of_pos_right hD).mp (lower.trans (upper.trans (physical_price (div_nonneg hM hD.le))))

end
end YangMillsSlicePrediction
