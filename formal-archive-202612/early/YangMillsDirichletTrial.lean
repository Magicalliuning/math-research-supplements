import Mathlib

namespace YangMillsDirichletTrial
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- For nested curl spaces, the loss of the diagonal is *exactly* the
squared distance between the two projected point sources. -/
theorem diagonal_loss (h : U ≤ V) (x : E) :
    inner ℝ x (V.starProjection x) - inner ℝ x (U.starProjection x) =
    ‖V.starProjection x - U.starProjection x‖^2 := by
  let p := U.starProjection x
  let q := V.starProjection x
  have hp : p∈U := U.starProjection_apply_mem _
  have hq : q∈V := V.starProjection_apply_mem _
  have a : inner ℝ (x-q) (q-p)=0 :=
    V.starProjection_inner_eq_zero x _ (V.sub_mem hq (h hp))
  have b : inner ℝ (x-q) p=0 := V.starProjection_inner_eq_zero x _ (h hp)
  have c : inner ℝ (x-p) p=0 := U.starProjection_inner_eq_zero x _ hp
  change inner ℝ x q - inner ℝ x p = ‖q-p‖^2
  rw [← real_inner_self_eq_norm_sq]
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at a
  rw [inner_sub_left] at b c
  simp only [inner_sub_left,inner_sub_right]
  rw [real_inner_comm p q]
  linarith only [a,b,c,real_inner_comm p q]

/-- The cutoff Coulomb potential gives an admissible interior curl y. -/
theorem trial_error (h : U ≤ V) (x y : E) (hy : y∈U) :
    inner ℝ x (V.starProjection x) - inner ℝ x (U.starProjection x)
      ≤ ‖V.starProjection x-y‖^2 := by
  rw [diagonal_loss U V h x]
  let p := U.starProjection x
  let q := V.starProjection x
  have hp : p∈U := U.starProjection_apply_mem _
  have hy' := U.sub_mem hp hy
  have b : inner ℝ (x-q) (p-y)=0 := V.starProjection_inner_eq_zero x _ (h hy')
  have c : inner ℝ (x-p) (p-y)=0 := U.starProjection_inner_eq_zero x _ hy'
  have ort : inner ℝ (q-p) (p-y)=0 := by
    rw [inner_sub_left] at b c ⊢
    linarith
  change ‖q-p‖^2 ≤ ‖q-y‖^2
  have eq : q-y=(q-p)+(p-y) := by abel
  rw [eq,norm_add_sq_real,ort]
  linarith [sq_nonneg ‖p-y‖]

end
end YangMillsDirichletTrial
