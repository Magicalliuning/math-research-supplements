import Mathlib

namespace YangMillsThermalCuts
open Finset
noncomputable section

private theorem tangent {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    x^(n+1)-y^(n+1) ≤ ((n:ℝ)+1)*x^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (hy.trans h)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h (n+1)) (sub_nonneg.mpr h)
    calc
      _ = x*(x^(n+1)-y^(n+1))+y^(n+1)*(x-y) := by ring
      _ ≤ x*(((n:ℝ)+1)*x^n*(x-y))+x^(n+1)*(x-y) := add_le_add h₁ h₂
      _ = _ := by push_cast; ring

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem moment (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, w i = 1) (k : ℕ) : (∑ i, w i*x i)^k ≤ ∑ i, w i*x i^k := by
  simpa only [smul_eq_mul] using (convexOn_pow k).map_sum_le
    (t:=univ) (w:=w) (p:=x) (fun i _ => hw i) hs (fun i _ => hx i)

/-- Finite spectral bases of two ordered transfers. Squared overlaps are
doubly stochastic; the diagonal of the removed transfer pays the loss. -/
theorem partition_loss (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ) (n : ℕ)
    (hw : ∀ i j, 0 ≤ w i j) (hb : ∀ j, 0 ≤ b j)
    (rows : ∀ i, ∑ j, w i j = 1) (cols : ∀ j, ∑ i, w i j = 1)
    (order : ∀ i, ∑ j, w i j*b j ≤ a i) :
    (∑ i, a i^(n+1))-(∑ j, b j^(n+1)) ≤
      ∑ i, ((n:ℝ)+1)*a i^n*(a i-∑ j, w i j*b j) := by
  have eqn : (∑ i, ∑ j, w i j*b j^(n+1)) = ∑ j, b j^(n+1) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,cols,one_mul]
  rw [← eqn,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := moment (w i) b (hw i) hb (rows i) (n+1)
  have h₂ := tangent (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (hb j)) (order i) n
  linarith only [h₁,h₂]

/-- Lower bound for the unnormalized Hilbert-Schmidt overlap between
the half-period propagators, in the eigenbasis of the smaller one. -/
theorem half_overlap (a : I → ℝ) (b : J → ℝ) (w : I → J → ℝ) (k : ℕ)
    (hw : ∀ i j, 0 ≤ w i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (cols : ∀ j, ∑ i, w i j = 1) (order : ∀ j, b j ≤ ∑ i, w i j*a i) :
    (∑ j, b j^(2*k)) ≤ ∑ j, b j^k*(∑ i, w i j*a i^k) := by
  apply Finset.sum_le_sum
  intro j _
  rw [show 2*k = k+k by omega,pow_add]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (hb j) (order j) k).trans
    (moment (fun i => w i j) a (fun i => hw i j) ha (cols j) k)) (pow_nonneg (hb j) k)

end
end YangMillsThermalCuts

