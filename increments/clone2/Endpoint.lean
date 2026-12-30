import Bell

noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]

/-- A fixed-dimension optimum. The remaining questions are arbitrary fixed linear maps. -/
structure Opt (X : State A B) (L : J → State A B →ₗ[ℝ] State A B) (q : ℝ) : Prop where
  positive : 0 < q
  equality : mass (read X) / 4 + rest L X = q * mass X
  comparison : ∀ (W : State A B) (U : Op (Label × B)), U ∈ unitaryGroup (Label × B) ℂ →
    mass (read (W * U)) / 4 + rest L W ≤ q * mass W

variable {X : State A B} {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

theorem null_input (h : Opt X L q) (P : Op (Label × B)) (p : Projection P) (hx : X * P = 0) :
    insert (read X) * P = 0 := by
  let Y := insert (read X)
  let a := (4 * q)⁻¹
  let D := a • (Y * P)
  have dp : D * P = D := by
    simp only [D,Matrix.smul_mul, Matrix.mul_assoc,p.idem]
  have hr : (X-D) * (1 - (2:ℝ) • P) = X+D := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,hx,dp,two_smul]
    abel
  have h₁ := h.comparison (X+D) 1 (one_mem _)
  have h₂ := h.comparison (X-D) _ (reflect_unit p)
  rw [Matrix.mul_one] at h₁
  rw [hr] at h₂
  have hh : 2 * pairing (read X) (read D) ≤ 4*q*mass D := by
    rw [read_add, plus, plus X] at h₁
    rw [read_add, plus, minus X] at h₂
    linarith only [h₁,h₂,midpoint L X D,h.equality,mnn (read D)]
  have eq : pairing (read X) (read D) = a * mass (Y * P) := by
    rw [adjoint]
    change pairing Y (a • (Y*P)) = _
    rw [scaleP,right_projection _ _ _ p]
    have e : pairing (Y * P) Y = pairing (Y * P) (Y * P) := by
      rw [right_projection _ _ _ p, Matrix.mul_assoc,p.idem]
    rw [e,pairing_self]
  have ae : 4*q*a = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) h.positive.ne')
  have hs : mass D = a^2 * mass (Y * P) := scaleM _ _
  rw [eq,hs,show 4*q*(a^2*mass (Y*P)) = a*mass (Y*P) by
    rw [sq,← mul_assoc,← mul_assoc,ae,one_mul]] at hh
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) h.positive)
  apply nonpos
  exact nonpos_of_mul_nonpos_right (by linarith only [hh] : a * mass (Y * P) ≤ 0) ha

theorem null_output (h : Opt X L q) (P : Op (Label × B)) (p : Projection P)
    (hy : insert (read X) * P = 0) : read (X * P) = 0 := by
  have ht := h.comparison X _ (reflect_unit p)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, read_sub, minus] at ht
  have he : pairing (read X) (read ((2:ℝ) • (X * P))) = 0 := by
    rw [adjoint, scaleP, right_projection _ _ P p, hy]
    simp [pairing]
  rw [he] at ht
  have hn : read ((2:ℝ) • (X * P)) = 0 := nonpos _ (by linarith only [ht,h.equality])
  rw [two_smul, read_add] at hn
  ext i j
  exact add_self_eq_zero.mp (Matrix.ext_iff.mpr hn i j)

end Clone2.Bell
