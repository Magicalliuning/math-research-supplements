import YangMillsMovingCut

namespace YangMillsWallReflection
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A wall conditional expectation P within the positive-time algebra.
Testing the residual by its reflection calculates its original OS seminorm;
P need not commute with that reflection. -/
theorem residual_reading (P : H →L[ℂ] H) (rev : H → H)
    (idem : ∀ f, P (P f)=P f) (symm : ∀ f g, inner ℂ (P f) g=inner ℂ f (P g))
    (f : H) :
    inner ℂ (rev (f-P f)) (f-P f) =
      inner ℂ (rev (f-P f)) f - inner ℂ (P (rev (f-P f))) (P f) := by
  rw [inner_sub_right,symm,idem]

/-- The collar covariance bound tested against the reflected residual
yields a square-root bound in the OS space. The field and its wall
approximant may depend on the cutoff. -/
theorem os_bound {v : ℂ} {s M ε : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (form : s^2 = v.re) (est : ‖v‖ ≤ 4*ε*M^2) :
    s ≤ 2*Real.sqrt ε*M := by
  have h := Complex.re_le_norm v
  have hn : 0 ≤ 2*Real.sqrt ε*M := by positivity
  have hh : (2*Real.sqrt ε*M)^2=4*ε*M^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hε]
    ring
  apply (sq_le_sq₀ hs hn).mp
  rw [form,hh]
  exact h.trans est
end
end YangMillsWallReflection
