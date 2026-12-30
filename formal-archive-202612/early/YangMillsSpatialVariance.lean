import Mathlib

namespace YangMillsSpatialVariance
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- Decoupled stationary rows have one surviving spatial face and depend
only on the time displacement. This identity includes winding times. -/
theorem row_sum {P T : Type*} [Fintype P] [DecidableEq P] [Fintype T] [AddCommGroup T]
    (G : T → ℝ) (x : P × T) :
    (∑ j : P × T, if j.1=x.1 then G (j.2-x.2) else 0) = ∑ t, G t := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x.2)) G

/-- Transfer a uniform return-kernel error for the two-point measurements
to the variance of a whole spatial action, accounting for every pair. -/
theorem total_second {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : Measure X)
    (F : I → X → ℝ) (integrablePair : ∀ i j, Integrable (fun x => F i x*F j x) μ)
    (K : I → I → ℝ) (S ε : ℝ) (approx : ∀ i j, |(∫ x, F i x*F j x ∂μ)-K i j| ≤ ε)
    (row : ∀ i, (∑ j, K i j) = S) :
    |(∫ x, (∑ i, F i x)^2 ∂μ) - Fintype.card I*S| ≤ (Fintype.card I:ℝ)^2*ε := by
  have sq (x) : (∑ i, F i x)^2 = ∑ i, ∑ j, F i x*F j x := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrablePair i j))]
  simp_rw [integral_finsetSum _ (fun j _ => integrablePair _ j)]
  have baseline : (∑ i, ∑ j, K i j) = Fintype.card I*S := by simp [row]
  rw [← baseline,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(∑ j, ∫ x, F i x*F j x ∂μ)-(∑ j, K i j)| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ _i : I, ∑ _j : I, ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => approx i j)
    _ = _ := by simp; ring

end
end YangMillsSpatialVariance
