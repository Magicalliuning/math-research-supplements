import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic

namespace YangMillsMovingCut
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The prediction errors of a reverse bridge martingale telescope even
when its one-time marginals and transition kernels vary with the cut. -/
theorem sum_innovations (x : ℕ → H)
    (orth : ∀ j, inner ℂ (x j-x (j+1)) (x (j+1))=0) (n : ℕ) :
    (∑ j ∈ Finset.range n, ‖x j-x (j+1)‖^2) + ‖x n‖^2 = ‖x 0‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have eqn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth n)
    rw [sub_add_cancel] at eqn
    simp only [← sq] at eqn
    linarith

/-- For any Hilbert-space conditional mean P, the exact change of the two
separated readings is the inner product of their discarded innovations. -/
theorem cut_reading (P : H →L[ℂ] H) (idem : ∀ f, P (P f)=P f)
    (symm : ∀ f g, inner ℂ (P f) g=inner ℂ f (P g)) (f g : H) :
    inner ℂ f g - inner ℂ (P f) (P g)=inner ℂ (f-P f) (g-P g) := by
  have h₁ := symm f (P g)
  have h₂ := symm (P f) g
  rw [idem] at h₁ h₂
  rw [inner_sub_left,inner_sub_right,inner_sub_right,← h₁,h₂]
  abel

/-- Sum over cuts after both predictions are normalized to norm at most
one. The arithmetic-geometric mean estimate costs a full reciprocal
buffer length, with no square-root loss. -/
theorem cut_average {n : ℕ} (hn : 0<n) (x y left right : ℕ → ℝ) {k b : ℝ}
    (hk : 0 ≤ k)
    (hx : ∀ j<n, x j^2 ≤ k*left j+b) (hy : ∀ j<n, y j^2 ≤ k*right j+b)
    (l : (∑ j ∈ Finset.range n, left j) ≤ 1)
    (r : (∑ j ∈ Finset.range n, right j) ≤ 1) :
    (∑ j ∈ Finset.range n, x j*y j)/(n:ℝ) ≤ k/n+b := by
  have pt (j : ℕ) (hj : j ∈ Finset.range n) :
      2*(x j*y j) ≤ k*left j + (k*right j+2*b) := by
    have h := Finset.mem_range.mp hj
    nlinarith [sq_nonneg (x j-y j),hx j h,hy j h]
  have s := Finset.sum_le_sum pt
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at s
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ)≠0)]
  linarith [mul_le_mul_of_nonneg_left l hk,mul_le_mul_of_nonneg_left r hk]

theorem fixed_cut_bad {u v p M : ℝ} (hp : 0 ≤ p) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    p*(u-v)^2 ≤ 4*M^2*p := by
  have dist : |u-v| ≤ 2*M := by linarith [abs_sub u v]
  have h := mul_self_le_mul_self (abs_nonneg (u-v)) dist
  have h₂ : (u-v)^2 ≤ 4*M^2 := by nlinarith [sq_abs (u-v)]
  linarith [mul_le_mul_of_nonneg_left h₂ hp]
end
end YangMillsMovingCut
