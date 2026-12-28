import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace YangMillsStarMaxwell
open BigOperators
noncomputable section

def center (b : Fin 6 → ℝ) : ℝ := (∑ i, b i)/6

/-- Exact cancellation of the first-order residual at the pivot minimizer. -/
theorem center_residual (b : Fin 6 → ℝ) : ∑ i, (b i - center b) = 0 := by
  simp [center,Finset.sum_sub_distrib]
  ring

theorem complete_square (b : Fin 6 → ℝ) (x : ℝ) :
    ∑ i, (b i - x)^2 = (∑ i, (b i - center b)^2) + 6*(x-center b)^2 := by
  have expand (i : Fin 6) : (b i-x)^2 =
      (b i-center b)^2 + (b i-center b)*(2*(center b-x)) + (x-center b)^2 := by ring
  simp_rw [expand,Finset.sum_add_distrib,← Finset.sum_mul,center_residual]
  simp

/-- At every frozen exterior the quadratic Maxwell action can be minimized
over all the eliminated links simultaneously. -/
theorem schur_minimum {I : Type*} [Fintype I] (b : I → Fin 6 → ℝ) :
    IsLeast (Set.range (fun u : I → ℝ => ∑ e, ∑ i, (b e i-u e)^2))
      (∑ e, ∑ i, (b e i-center (b e))^2) := by
  constructor
  · exact ⟨fun e => center (b e),rfl⟩
  · rintro _ ⟨u,rfl⟩
    apply Finset.sum_le_sum
    intro e _
    rw [complete_square (b e) (u e)]
    linarith [sq_nonneg (u e-center (b e))]

/-- For any extension of a retained field, the Schur correction is the sum
of squared bare Maxwell residuals divided by the pivot diagonal (six). -/
theorem schur_correction {I : Type*} [Fintype I] (b : I → Fin 6 → ℝ) (u : I → ℝ) :
    (∑ e, ∑ i, (b e i-u e)^2) - (∑ e, ∑ i, (b e i-center (b e))^2) =
      ∑ e, (∑ i, (u e-b e i))^2 / 6 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [complete_square (b e) (u e),Finset.sum_sub_distrib]
  simp [center]
  ring

/-- Ordered staple pairs count each six-step trace deficit twice. -/
theorem pair_variance (b : Fin 6 → ℝ) :
    (∑ i, ∑ j, (b i-b j)^2) = 12*∑ i, (b i-center b)^2 := by
  have row (i : Fin 6) : (∑ j, (b i-b j)^2) =
      (∑ j, (b j-center b)^2) + 6*(b i-center b)^2 := by
    rw [← complete_square b (b i)]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [row,Finset.sum_add_distrib]
  simp [← Finset.mul_sum]
  ring

def pairCost (b : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, (1 - Real.cos (t*(b i-b j))))/2

theorem pair_first (b : Fin 6 → ℝ) (t : ℝ) :
    HasDerivAt (pairCost b) ((∑ i, ∑ j, Real.sin (t*(b i-b j))*(b i-b j))/2) t := by
  unfold pairCost
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa [Pi.sub_def,id_def] using (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).mul_const (b i-b j)).cos)

/-- The radial pair deficit has second derivative six times the local Maxwell variance. -/
theorem pair_second (b : Fin 6 → ℝ) :
    HasDerivAt (deriv (pairCost b)) (6*∑ i, (b i-center b)^2) 0 := by
  have eqn : deriv (pairCost b) = fun t => (∑ i, ∑ j, Real.sin (t*(b i-b j))*(b i-b j))/2 :=
    funext fun t => (pair_first b t).deriv
  rw [eqn]
  have hval : 6*(∑ i, (b i-center b)^2) = (∑ i, ∑ j, (b i-b j)^2)/2 := by rw [pair_variance]; ring
  rw [hval]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa [id_def,pow_two] using ((((hasDerivAt_id (0:ℝ)).mul_const (b i-b j)).sin).mul_const (b i-b j))

end
end YangMillsStarMaxwell
