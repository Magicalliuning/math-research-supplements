import WalkLens

/-! One algebraic recurrence for rational containing balls. It may be
used in either direction of the intermediate-point inequality. -/
open Set
noncomputable section
namespace V13.FanCover

def encloses (k : ℕ) (b s : ℝ) :=
  ∀ {K : Set E} {g X Y : E}, Walk K g k X Y →
    ‖(Y-g)-b • (X-g)‖^2 ≤ s*‖X-g‖^2

theorem asShell {k : ℕ} {b s : ℝ} (h : encloses k b s) : shell k b s := by
  intro ι X i j w
  have t := h w
  simpa only [sub_zero] using t

theorem oneBall : encloses 1 (1/2) (1/4) := by
  intro K g X Y w
  cases w with
  | @cons _ _ B _ _ step tail =>
    cases tail
    unfold canStep at step
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
      real_inner_comm (X-g) (Y-g)]
    linarith only [step]

theorem chainStep {X Y Z : E} {b s t : ℝ} (step : canStep X Y)
    (ball : ‖Z-b • Y‖^2 ≤ s*‖Y‖^2) (tn : 0 ≤ t) (st : s ≤ t) :
    (t-s)*‖Z‖^2 - b*t*inner ℝ X Z - (t^2/4)*‖X‖^2 ≤ 0 := by
  have inside := sq_nonneg ‖(t+b^2-s) • Y-(b • Z+(t/2) • X)‖
  have non : 0 ≤ t+b^2-s := by linarith only [sq_nonneg b,st]
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right] at ball
  unfold canStep at step
  rw [← real_inner_self_eq_norm_sq] at inside
  simp only [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm X Y,real_inner_comm X Z,real_inner_comm Z Y,
    real_inner_self_eq_norm_sq] at inside
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at inside
  linarith only [inside,mul_le_mul_of_nonneg_left ball non,
    mul_le_mul_of_nonneg_left step (mul_nonneg non tn)]

theorem iterateBall {k : ℕ} {a b s t q : ℝ} (h : encloses k b s)
    (tn : 0 ≤ t) (big : s < t) (eq : 2*(t-s)*a = b*t)
    (rad : (t-s)*(q-a^2) = t^2/4) : encloses (k+1) a q := by
  intro K g X Z walk'
  cases walk' with
  | @cons _ _ Y _ _ step tail =>
    have le := chainStep step (h tail) tn big.le
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr big)).mp
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
      real_inner_comm (X-g) (Z-g)]
    linarith only [le,congrArg (fun u => u * inner ℝ (X-g) (Z-g)) eq,
      congrArg (fun u => u * ‖X-g‖^2) rad]

end V13.FanCover
#print axioms V13.FanCover.oneBall
#print axioms V13.FanCover.chainStep
#print axioms V13.FanCover.iterateBall
