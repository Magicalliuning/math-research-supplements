import ScalarDual

/-! Testing an interior law through one cone row and k interior rows.
The power-weighted primitive is monotone. This works in every dimension. -/
noncomputable section
open MeasureTheory Set
namespace ConeRows

private lemma mul_deriv {d : ℕ} (hd : 0 < d) (r : ℝ) :
    r * ((d:ℝ)*r^(d-1)) = d*r^d := by
  rw [mul_left_comm, ← pow_succ',Nat.sub_add_cancel hd]

lemma scale_scalar {d : ℕ} (hd : 0 < d) (k : ℕ) (U B : ℝ → ℝ) (b : ℝ)
    (hc : Continuous U)
    (hp : ∀ r ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => t^d * U t) (d*r^(d-1)*B r) r)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1, b ≤ k * U r + B r) :
    b ≤ ((k:ℝ)+1) * U 1 := by
  let F := fun r : ℝ => r^(d*(k+1)) * (((k:ℝ)+1)*U r-b)
  let G := fun r : ℝ => r^(d*k) * (((k:ℝ)+1)*(r^d * U r)-b*r^d)
  have hfg : F = G := by
    funext r
    unfold F G
    rw [Nat.mul_add, Nat.mul_one,pow_add]
    ring
  have diff (r : ℝ) (h : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F ((↑(d*k):ℝ)*r^(d*k-1) * (((k:ℝ)+1)*(r^d * U r)-b*r^d) +
        r^(d*k)*(((k:ℝ)+1)*(d*r^(d-1)*B r)-b*(d*r^(d-1)))) r := by
    rw [hfg]
    have hq (a : ℕ) : HasDerivAt (fun t : ℝ => t^a) (a*r^(a-1)) r := by
      have ha := (hasDerivAt_id' r).pow a
      rw [mul_one] at ha
      exact ha
    exact (hq (d*k)).mul (((hp r h).const_mul ((k:ℝ)+1)).sub ((hq d).const_mul b))
  have hm : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (show Continuous F by unfold F; fun_prop).continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (diff r hr).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro r hr
    have h₀ : 0 < r := hr.1
    have hmul : r * ((↑(d*k):ℝ)*r^(d*k-1)) = ↑(d*k)*r^(d*k) := by
      by_cases hh : d*k = 0
      · simp [hh]
      exact mul_deriv (Nat.pos_of_ne_zero hh) r
    apply nonneg_of_mul_nonneg_right _ h₀
    rw [(diff r hr).deriv]
    have he : r * (↑(d*k)*r^(d*k-1) * (((k:ℝ)+1)*(r^d*U r)-b*r^d) +
        r^(d*k)*(((k:ℝ)+1)*(d*r^(d-1)*B r)-b*(d*r^(d-1)))) =
        ↑d*((k:ℝ)+1)*r^(d*k)*r^d*(k*U r + B r - b) := by
      rw [mul_add,← mul_assoc,hmul]
      have hd' := mul_deriv hd r
      push_cast
      linear_combination (r^(d*k)*(((k:ℝ)+1)*B r-b)) * hd'
    rw [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (ht r hr))
  have he := hm (left_mem_Icc.mpr (zero_le_one' ℝ)) (right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hz : d * (k+1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hd (Nat.succ_pos _))
  simpa [F,zero_pow hz] using he

#print axioms scale_scalar
end ConeRows
