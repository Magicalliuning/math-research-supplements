import Mathlib
namespace YangMillsDirichletBudget
open MeasureTheory Filter Finset
noncomputable section

/-- The trace lost on restricting the curl projector to a b-step box
is a boundary-order polynomial. Here all six orientations count. -/
theorem deficiency (b : ℝ) :
    6*b^2*(b+1)^2/2-(3*b+1)*(b-1)^3 = 14*b^3-3*b^2+1 := by ring

/-- To bound a diagonal deficit in the core of a larger box, translate
every plaquette of one orientation in the small box to that face.
Monotonicity compares the core deficit to each smaller-box deficit. -/
theorem translate_average {ι : Type*} [Fintype ι] (v : ι → ℝ) {d A : ℝ}
    (small : ∀ i, d ≤ v i) (surface : ∑ i, v i ≤ A) :
    (Fintype.card ι : ℝ)*d ≤ A := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : ι => d) (g:=v) (fun i _ => small i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h.trans surface

/-- Add the six conditional Gaussian lower bounds before applying the
pressure budget. Each nonnegative squared conditional mean is controlled. -/
theorem six_means (energy variance shift : Fin 6 → ℝ) {g p ε δ : ℝ}
    (hg : 0 ≤ g) (mass : ∀ i, 0 ≤ shift i)
    (traceBound : ∀ i, 1/2-δ ≤ variance i)
    (conditional : ∀ i, p*(g*variance i)+shift i ≤ 2*energy i+ε)
    (prob : 0 ≤ p) (total : ∑ i, energy i ≤ 3*g/2+ε) (j : Fin 6) :
    shift j ≤ 3*g*(1-p)+6*p*g*δ+8*ε := by
  have one (i : Fin 6) : p*g*(1/2-δ)+shift i ≤ 2*energy i+ε := by
    have h := mul_le_mul_of_nonneg_left (traceBound i) (mul_nonneg prob hg)
    linarith only [h,conditional i]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum] at all
  have sub : shift j ≤ ∑ i, shift i := Finset.single_le_sum (fun i _ => mass i) (Finset.mem_univ j)
  linarith only [all,total,sub]

/-- Vanishing covariance error at growing microscopic time survives
multiplication by the eighth power of that time. -/
theorem renormalized {x y t err : ℝ} (ht : 0 ≤ t) (close : |x-y| ≤ err) :
    |t^8*x-t^8*y| ≤ t^8*err := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg ht 8)]
  exact mul_le_mul_of_nonneg_left close (pow_nonneg ht 8)

end
end YangMillsDirichletBudget
