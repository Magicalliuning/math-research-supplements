import Mathlib
namespace YangMillsPrivateRefresh
open Finset MeasureTheory
noncomputable section

/-- Private link coordinates are independent on the comparison product
of Lie balls. Their centered increments give an orthogonal family even
if the coefficients change sign. -/
theorem orthogonal_cost {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) (f : I → X → ℝ) (a : I → ℝ)
    (int : ∀ i j, Integrable (fun x => f i x*f j x) μ)
    (disjoint : ∀ i j, i≠j → (∫ x,f i x*f j x ∂μ)=0) :
    (∫ x, (∑ i, a i*f i x)^2 ∂μ) = ∑ i, a i^2*(∫ x, f i x*f i x ∂μ) := by
  have eqn (x : X) : (∑ i, a i*f i x)^2 =
      ∑ i, ∑ j, (a i*a j)*(f i x*f j x) := by
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [eqn]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (int i j).const_mul (a i*a j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (int i j).const_mul (a i*a j))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ h
    rw [disjoint i j (Ne.symm h),mul_zero]
  · simp

/-- A uniform remainder on a fixed star preserves a coefficient-norm
lower bound for every signed sum on that star. -/
theorem stable_cost {H : Type*} [SeminormedAddCommGroup H] (exact leading : H)
    {c e N : ℝ} (hN : 0≤N) (he : e≤c/2)
    (signal : c*N ≤ ‖leading‖) (err : ‖leading-exact‖ ≤ e*N) :
    (c/2)*N ≤ ‖exact‖ := by
  have ht := norm_sub_le (leading-exact) (-exact)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at ht
  linarith only [ht,signal,err,mul_le_mul_of_nonneg_right he hN]

end
end YangMillsPrivateRefresh
