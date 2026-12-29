import ScalarLimit
import CubicScalar

/-! The scalar example for the two arcs would be excluded by the W333
cubic estimate. This implication is conditional on that separate estimate. -/
noncomputable section
open scoped Real
namespace Qutrit.Cubic
open Qutrit.TailSix

def cubeSum (x : Spec) : ℝ := ∑ i, x i^3
def floor3 (P : ℝ) : ℝ := 3*P-73/64 - 3*P^2/4

theorem cube_cap (x : Spec) : cubeSum x ≤ √(squareSum x)*squareSum x := by
  unfold cubeSum
  conv_rhs => rhs; unfold squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : x i ≤ √(squareSum x) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [show (x i)^3 = x i * x i^2 by ring]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem necessary {w z : Spec} (ht : squareSum z = squareSum w)
    (hc : floor3 (squareSum w) ≤ cubeSum w + cubeSum z) :
    floor3 (squareSum w) ≤ cubeSum w + √(squareSum w)*squareSum w := by
  have h := cube_cap z
  rw [ht] at h
  exact hc.trans (add_le_add_right h _)

theorem sample_excluded :
    ¬ ∃ z : Spec, squareSum z = squareSum sampleW ∧
      floor3 (squareSum sampleW) ≤ cubeSum sampleW + cubeSum z := by
  rintro ⟨z,ht,hc⟩
  have hh := necessary ht hc
  have hsq : squareSum sampleW = 4597/5000 := by norm_num [squareSum,sampleW,Fin.sum_univ_succ]
  rw [hsq] at hh
  have hr : √((4597:ℝ)/5000) ≤ 24/25 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  norm_num [cubeSum,sampleW,Fin.sum_univ_succ,floor3] at hh
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4597)] at hr
  linarith

#print axioms sample_excluded
end Qutrit.Cubic
