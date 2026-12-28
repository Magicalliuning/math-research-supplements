import Mathlib

namespace YangMillsSlabCollar
open Finset
noncomputable section
variable {I J K : Type*}

/-- Pointwise projective cross-ratio bound, without division by a kernel. -/
def Cross (A : I → J → ℝ) (r : ℝ) : Prop :=
  ∀ x x' y y', A x y * A x' y' ≤ r * (A x y' * A x' y)

/-- Integrating against an arbitrary nonnegative end kernel preserves
the cross-ratio bound of the right collar. The end kernel may couple all
spatial components. -/
theorem right_collar [Fintype K] (E : I → K → ℝ) (B : K → J → ℝ)
    (hE : ∀ i k, 0 ≤ E i k) {r : ℝ} (hB : Cross B r) :
    Cross (fun i j => ∑ k, E i k * B k j) r := by
  intro x x' y y'
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have h := mul_le_mul_of_nonneg_left (hB b a y y') (mul_nonneg (hE x b) (hE x' a))
  linarith only [h]

theorem two_arcs (A B : I → J → ℝ) {r s : ℝ} (ar : 0 ≤ r)
    (a : ∀ i j, 0 ≤ A i j) (b : ∀ i j, 0 ≤ B i j) (ha : Cross A r) (hb : Cross B s) :
    Cross (fun i j => A i j*B i j) (r*s) := by
  intro x x' y y'
  have h := mul_le_mul (ha x x' y y') (hb x x' y y')
    (mul_nonneg (b x y) (b x' y')) (mul_nonneg ar (mul_nonneg (a x y') (a x' y)))
  linarith only [h]

/-- This comparison is relative to both actual marginals, so rare
endpoint tests need no uniform L-infinity bound. -/
theorem joint_marginals [Fintype I] [Fintype J] (A : I → J → ℝ) {r : ℝ}
    (h : Cross A r) (x : I) (y : J) :
    A x y * (∑ i, ∑ j, A i j) ≤ r * ((∑ j, A x j) * (∑ i, A i y)) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [mul_comm (A i y) (A x j)] using h x i y j

end
end YangMillsSlabCollar
