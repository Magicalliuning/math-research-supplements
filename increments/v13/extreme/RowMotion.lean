import BoxMotion
import Remainder

/-! Uniform control of each centered tree comparison from raw vertex errors. -/
noncomputable section
namespace V13.Orbit.Motion

variable {ι : Type} [Fintype ι] {v w : ι → E} {r : ι} {δ : ℝ}

theorem squared {x : E} {a : ℝ} (le : ∀ j, |x j| ≤ a) : ‖x‖^2 ≤ 3*a^2 := by
  have h (j : Fin 3) : ‖x j‖^2 ≤ a^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le j) _
  rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)).trans (by simp)

theorem productBound (u x y : E) {a : ℝ} (nn : 0 ≤ a)
    (b : ‖x‖^2*‖y‖^2 ≤ a^2) :
    |inner ℝ u x * inner ℝ u y| ≤ a * ‖u‖^2 := by
  have h : ‖x‖*‖y‖ ≤ a := le_of_sq_le_sq (by rw [mul_pow];exact b) nn
  rw [abs_mul]
  refine (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = ‖x‖*‖y‖*‖u‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem lossBound (bv : box v r) (bw : box w r) (q : close v w δ)
    (p : ι → ι) (i : ι) (u : E) :
    |loss v p u i - loss w p u i| ≤ 225*δ*‖u‖^2 := by
  have hn : 0 ≤ δ := (abs_nonneg _).trans (q i 0)
  have cent : ‖spoke v i-spoke w i‖^2 ≤ 3*(36*δ)^2 :=
    squared fun k => centered bv bw q i k
  have edge : ‖(v i-v (p i))-(w i-w (p i))‖^2 ≤ 3*(2*δ)^2 := by
    apply squared
    intro k
    change |(v i k-v (p i) k)-(w i k-w (p i) k)| ≤ _
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith only [q i k,q (p i) k]
  have first := productBound u (spoke v i-spoke w i) (v i-v (p i)) (a:=216*δ)
    (by positivity) ((mul_le_mul cent (diameterSq bv i (p i)) (sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  have second := productBound u (spoke w i) ((v i-v (p i))-(w i-w (p i))) (a:=9*δ)
    (by positivity) ((mul_le_mul (show ‖spoke w i‖^2 ≤ 27/4 by linarith only [radiusSq bw i])
      edge (sq_nonneg _) (by norm_num)).trans_eq (by ring))
  have diff : loss v p u i - loss w p u i =
      inner ℝ u (spoke v i-spoke w i) * inner ℝ u (v i-v (p i)) +
      inner ℝ u (spoke w i) * inner ℝ u ((v i-v (p i))-(w i-w (p i))) := by
    unfold loss
    rw [inner_sub_right u (spoke v i),inner_sub_right u (v i-v (p i))]
    ring
  rw [diff]
  apply (abs_add_le _ _).trans
  exact (add_le_add first second).trans_eq (by ring)

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.lossBound
