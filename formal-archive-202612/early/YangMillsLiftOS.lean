import Mathlib.Tactic

/-! Reflection norm consequence of one-sided center replacement, with no
identification of a selected thermodynamic phase assumed. -/
namespace YangMillsLiftOS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem os_norm (x y : H) {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p)
    (comparison : ‖inner ℂ (x-y) (x-y)‖ ≤ 4*M^2*p) :
    ‖x-y‖ ≤ 2*M*Real.sqrt p := by
  rw [inner_self_eq_norm_sq_to_K] at comparison
  change ‖((‖x-y‖ : ℝ) : ℂ)^2‖ ≤ _ at comparison
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at comparison
  have s := Real.sq_sqrt hp
  have hn : 0 ≤ 2*M*Real.sqrt p := by positivity
  apply le_of_sq_le_sq _ hn
  rwa [mul_pow,s,show (2*M)^2=4*M^2 by ring]

theorem projected_error (P : H →L[ℂ] H) (hP : ‖P‖ ≤ 1) (x y : H) :
    ‖P x - P y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact (P.le_opNorm (x-y)).trans (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg (x-y)))

omit [InnerProductSpace ℂ H] in
theorem limit_state (f g : ℕ → H) (w : ℕ → ℝ)
    (err : ∀ n, ‖f n-g n‖ ≤ w n) (vanish : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => f n - g n) Filter.atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) err vanish)
end YangMillsLiftOS
