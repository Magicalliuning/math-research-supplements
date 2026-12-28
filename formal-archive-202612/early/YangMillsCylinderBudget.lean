import Mathlib

namespace YangMillsCylinderBudget
open Finset
noncomputable section

theorem column_le_block {c total b j : ℝ} (hc : 0 < c) (hct : c ≤ total)
    (hb : 1 < b) (hj : 1 ≤ j) (cap : Real.log total / Real.log b ≤ (j^2)⁻¹) :
    c ≤ b := by
  have lg := Real.log_pos hb
  have jp : (1:ℝ) ≤ j^2 := by nlinarith [sq_nonneg (j-1)]
  have small : (j^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ jp
  have h := (div_le_iff₀ lg).mp (cap.trans small)
  rw [one_mul] at h
  exact (Real.log_le_log_iff hc (by linarith)).mp ((Real.log_le_log hc hct).trans h)

/-- Applied to the coefficients read backwards from the reference label.
D is the actual product of the lattice blocking factors. -/
theorem inverse_terminal (D c B x : ℕ → ℝ) (hd : ∀ i, D (i+1)=B i*D i)
    (hpos : ∀ i, 0 ≤ B i) (hc : ∀ i, c i ≤ B i) (hx : ∀ i, 0 ≤ x i)
    {r N : ℕ} (hr : r ≤ N) (step : ∀ i, r ≤ i → i < N → x (i+1) ≤ c i*x i)
    (dp : 0 ≤ D r) :
    x N * D r ≤ D N * x r := by
  have H (n : ℕ) (hn : r ≤ n) : n ≤ N → x n*D r ≤ D n*x r := by
    induction n, hn using Nat.le_induction with
    | base => intro _; rw [mul_comm]
    | succ i hi ih =>
      intro hN
      calc
        _ ≤ (B i*x i)*D r := mul_le_mul_of_nonneg_right
          ((step i hi (by omega)).trans (mul_le_mul_of_nonneg_right (hc i) (hx _))) dp
        _ = B i*(x i*D r) := mul_assoc .. 
        _ ≤ B i*(D i*x r) := mul_le_mul_of_nonneg_left (ih (by omega)) (hpos _)
        _ = _ := by rw [hd,mul_assoc]
  exact H N hr le_rfl

/-- The fixed finite basis of local polynomials can be evaluated uniformly
on all configurations once its coordinate vector is bounded. -/
theorem source_norm {I : Type*} [Fintype I] (v s P : I → ℂ) {t C : ℝ}
    (ct : 0 ≤ t) (hp : ∀ i, ‖P i‖ ≤ C) (hs : ∀ i, ‖s i‖ ≤ t) :
    ‖∑ i, (s i*v i)*P i‖ ≤ (∑ i, ‖v i‖) * (t*C) := by
  apply (norm_sum_le ..).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  simp only [norm_mul]
  calc
    _ ≤ (t*‖v i‖)*C := mul_le_mul (mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _))
      (hp i) (norm_nonneg _) (mul_nonneg ct (norm_nonneg _))
    _ = _ := by ring

end
end YangMillsCylinderBudget
