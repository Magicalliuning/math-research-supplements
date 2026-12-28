import Mathlib

namespace YangMillsWordGram
open Finset
noncomputable section

/-- A telescoping comparison of conditional local replacements; dependence
of the remaining exterior product is allowed in each one-step estimate. -/
theorem telescope (x : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (h : ∀ j < n, |x (j+1)-x j| ≤ δ) : |x n-x 0| ≤ n*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ |x (n+1)-x n| + |x n-x 0| := abs_sub_le _ _ _
      _ ≤ δ+n*δ := add_le_add (h n (by omega)) (ih fun j hj => h j (by omega))
      _ = _ := by push_cast; ring

/-- For a complex superposition, entrywise errors in a filtered Gram
matrix cost one factor of the number of words relative to l2 mass. -/
theorem error_form {ι : Type*} [Fintype ι] (a : ι → ℂ) (E : ι → ι → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (bound : ∀ i j, ‖E i j‖ ≤ δ) :
    ‖∑ i, ∑ j, star (a i)*E i j*a j‖ ≤
      δ*(Fintype.card ι : ℝ)*(∑ i, ‖a i‖^2) := by
  have one (i : ι) : ‖∑ j, star (a i)*E i j*a j‖ ≤ ∑ j, ‖a i‖*δ*‖a j‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_mul,norm_star]
    gcongr
    exact bound i j
  have all := (norm_sum_le Finset.univ (fun i => ∑ j, star (a i)*E i j*a j)).trans
    (Finset.sum_le_sum fun i _ => one i)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun _ : ι => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cs
  apply all.trans
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_left cs hδ
  nlinarith only [h]

/-- Convert the two estimates for the centered words into a relative
bound, including arbitrary complex coefficients depending on the mesh. -/
theorem relative {q heat mass low err diag delay : ℝ} 
    (hd : 0 ≤ delay) (hn : 0 ≤ diag+err)
    (zeroTime : mass/2 ≤ q) (atTime : heat ≤ (diag+err)*mass)
    (thermal : low ≤ delay*heat) : low ≤ 2*delay*(diag+err)*q := by
  have r := mul_le_mul_of_nonneg_left atTime hd
  have s := mul_le_mul_of_nonneg_left (show mass ≤ 2*q by linarith)
    (mul_nonneg hd hn)
  linarith only [thermal,r,s,show delay*((diag+err)*mass) = delay*(diag+err)*mass by ring,
    show delay*(diag+err)*(2*q) = 2*delay*(diag+err)*q by ring]

end
end YangMillsWordGram
