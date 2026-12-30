import YangMillsFisherDisk

namespace YangMillsFisherZero
open Complex Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

/-- The susceptibility forces a complex zero of the partition itself.
Only an exponential-type bound, the normalization, and centering are used. -/
theorem exists_zero (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (z0 : Z 0 = 1)
    (mean : deriv Z 0 = 0) {M r R : ℝ} (hm : 0 < M) (hr : 0 < r) (hR : r < R)
    (bound : ∀ z ∈ closedBall (0:ℂ) r, ‖Z z‖ ≤ Real.exp (M*r))
    (variance : 4*M/r < ‖iteratedDeriv 2 Z 0‖) : ∃ z ∈ ball (0:ℂ) R, Z z = 0 := by
  by_contra! hn
  let U := ball (0:ℂ) R
  have mem : (0:ℂ) ∈ U := mem_ball_self (hr.trans hR)
  have small : closedBall (0:ℂ) r ⊆ U := closedBall_subset_ball hR
  have fZ : DifferentiableOn ℂ Z U := hZ.differentiableOn
  have dZ : DifferentiableOn ℂ (deriv Z) U := fZ.deriv isOpen_ball
  have prim := (dZ.div fZ hn).isExactOn_ball
  obtain ⟨g,hg0,dg⟩ := prim.with_val_at 0 0
  have ag : DifferentiableOn ℂ g U := fun w hw => (dg w hw).differentiableAt.differentiableWithinAt
  let F := fun w => Z w * Complex.exp (-g w)
  have flat (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    have h := (hZ w).hasDerivAt.mul (Complex.hasDerivAt_exp _ |>.comp w (dg w hw).neg)
    convert h using 1
    all_goals first | rfl | (change 0 = deriv Z w * Complex.exp (-g w) + Z w*(Complex.exp (-g w)* -(deriv Z w/Z w)); field_simp [hn w hw]; ring)
  have constF : EqOn F (fun _ => 1) U := by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) R).isPreconnected
      (fun w hw => (flat w hw).differentiableAt.differentiableWithinAt) (differentiableOn_const (1:ℂ))
    · intro w hw
      simp [(flat w hw).deriv]
    · exact mem
    · simp [F,hg0,z0]
  have logEq (w : ℂ) (hw : w ∈ U) : Z w = Complex.exp (g w) := by
    have h := constF hw
    change Z w * Complex.exp (-g w) = 1 at h
    rw [Complex.exp_neg] at h
    simpa [mul_assoc,Complex.exp_ne_zero] using congrArg (fun z => z*Complex.exp (g w)) h
  have gcap (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) : (g w).re ≤ M*r := by
    have h := bound w hw
    rwa [logEq w (small hw),Complex.norm_exp,Real.exp_le_exp] at h
  have gd0 : deriv g 0 = 0 := by simpa [mean,z0] using (dg 0 mem).deriv
  have geq : deriv g =ᶠ[𝓝 (0:ℂ)] fun w => deriv Z w / Z w :=
    (isOpen_ball.eventually_mem mem).mono fun w hw => (dg w hw).deriv
  have gsecond : iteratedDeriv 2 g 0 = iteratedDeriv 2 Z 0 := by
    simp only [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    rw [geq.deriv_eq]
    have hz' := (dZ.differentiableAt (isOpen_ball.mem_nhds mem)).hasDerivAt.div
      (hZ 0).hasDerivAt (hn 0 mem)
    change deriv (deriv Z / Z) 0 = deriv (deriv Z) 0
    simpa [z0,mean] using hz'.deriv
  have dcl : DiffContOnCl ℂ g (ball (0:ℂ) r) :=
    ⟨ag.mono (ball_subset_ball hR.le), ag.continuousOn.mono ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans small)⟩
  have analytic := ag.analyticAt (isOpen_ball.mem_nhds mem)
  have H := YangMillsFisherDisk.log_susceptibility hm hr g dcl analytic.contDiffAt hg0 gd0 gcap
  exact (not_le_of_gt variance) (gsecond ▸ H)

end
end YangMillsFisherZero
