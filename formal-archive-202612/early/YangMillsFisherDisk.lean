import Mathlib

namespace YangMillsFisherDisk
open Complex Set Metric Filter
noncomputable section

private theorem denominator_ne {c : ℝ} (hc : 0 < c) (w : ℂ) (hw : w.re ≤ c) :
    (2*c : ℝ) - w ≠ (0:ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  linarith

private theorem disk_bound {c : ℝ} (hc : 0 < c) (w : ℂ) (hw : w.re ≤ c) :
    ‖w / ((2*c : ℝ)-w)‖ ≤ 1 := by
  rw [norm_div]
  apply (div_le_one (norm_pos_iff.mpr (denominator_ne hc w hw))).mpr
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_mul_neg]
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hw)]

/-- Centered bounded real action, on any disk admitting its normalized
holomorphic log partition g. The upper bound uses only Re g, not |g|. -/
theorem log_susceptibility {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g (ball 0 r)) (smooth : ContDiffAt ℂ 2 g 0)
    (z : g 0 = 0) (centered : deriv g 0 = 0)
    (cap : ∀ x ∈ closedBall (0:ℂ) r, (g x).re ≤ M*r) :
    ‖iteratedDeriv 2 g 0‖ ≤ 4*M/r := by
  let c := M*r
  have hc : 0 < c := mul_pos hM hr
  let C : ℂ := (2*c : ℝ)
  have cne : C ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : (2:ℝ)*c ≠ 0)
  let f := fun w : ℂ => w/(C-w)
  have hfg : DiffContOnCl ℂ (f ∘ g) (ball 0 r) := by
    have nz : ∀ w ∈ closure (ball (0:ℂ) r), C-g w ≠ 0 := by
      intro w hw
      exact denominator_ne hc _ (cap w (closure_minimal ball_subset_closedBall isClosed_closedBall hw))
    exact ⟨hg.1.div (hg.const_sub C).1 (fun w hw => nz w (subset_closure hw)),
      hg.2.div (hg.const_sub C).2 nz⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hfg
    (fun w hw => disk_bound hc _ (cap w (sphere_subset_closedBall hw)))
  have at0 : ContDiffAt ℂ 2 f (g 0) := by
    rw [z]
    exact contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by simpa using cne)
  have der : deriv f 0 = 1/C := by
    have h' := (hasDerivAt_id (0:ℂ)).div
      ((hasDerivAt_const (0:ℂ) C).sub (hasDerivAt_id (0:ℂ))) (by simpa using cne)
    change deriv (fun w : ℂ => w/(C-w)) 0 = _
    convert h'.deriv using 1
    all_goals first | rfl | (simp; field_simp)
  rw [iteratedDeriv_comp_two at0 smooth,centered,z,der] at h
  have cn : ‖C‖ = 2*c := by simp [C,Real.norm_eq_abs,abs_of_pos hc]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add,norm_mul,norm_div,norm_one,cn] at h
  norm_num at h
  dsimp [c] at h
  field_simp [ne_of_gt hM,ne_of_gt hr] at h ⊢
  nlinarith [mul_pos hM hr]

end
end YangMillsFisherDisk
