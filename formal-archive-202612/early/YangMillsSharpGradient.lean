import Mathlib

namespace YangMillsSharpGradient
noncomputable section

def peak (m : ℝ) : ℝ := (1 + Real.sqrt (1+4*m^2))/2

theorem peak_ge (m : ℝ) : 1 ≤ peak m := by
  have h : 1 ≤ Real.sqrt (1+4*m^2) := by
    calc
      (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])
  unfold peak; linarith

theorem peak_eq (m : ℝ) : (peak m)^2 - peak m = m^2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1+4*m^2 by positivity)
  unfold peak; nlinarith

/-- Exact optimal coefficient at time one, on a mass shell and its interior. -/
theorem envelope {m t x : ℝ} (ht : 0 ≤ t) (h : m^2 ≤ t^2-x^2) :
    |x| *Real.exp (-t) ≤ Real.sqrt (peak m)*Real.exp (-peak m) := by
  let u := peak m
  have hu : 1 ≤ u := peak_ge m
  have hp : u^2-u=m^2 := peak_eq m
  have hu0 : 0 ≤ u := by linarith
  have hdiff : u-1 ≤ t := by
    apply (sq_le_sq₀ (by linarith) ht).mp
    nlinarith [sq_nonneg x]
  have hlin : 0 ≤ 1+(t-u) := by linarith
  have sq : (Real.sqrt u)^2=u := Real.sq_sqrt hu0
  have domin : |x| ≤ Real.sqrt u * (1+(t-u)) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hlin)).mp
    rw [sq_abs,mul_pow,sq]
    nlinarith [mul_nonneg (show 0 ≤ u-1 by linarith) (sq_nonneg (t-u))]
  calc
    _ ≤ (Real.sqrt u*(1+(t-u)))*Real.exp (-t) :=
      mul_le_mul_of_nonneg_right domin (Real.exp_pos _).le
    _ ≤ (Real.sqrt u*Real.exp (t-u))*Real.exp (-t) := by
      gcongr
      linarith [Real.add_one_le_exp (t-u)]
    _ = Real.sqrt u * Real.exp (-u) := by
      rw [mul_assoc,← Real.exp_add]; congr 2; ring

end
end YangMillsSharpGradient
