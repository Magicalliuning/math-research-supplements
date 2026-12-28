import OptLocal
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def slack (Q : Op) (u : ℝ) (A : Op) := A.trace.re * u - (A*Q).trace.re
theorem slack_add (Q : Op) (u : ℝ) (A B : Op) :
    slack Q u (A+B) = slack Q u A + slack Q u B := by
  simp only [slack,Matrix.add_mul,trace_add,Complex.add_re]
  ring
theorem slack_scale (Q : Op) (u r : ℝ) (A : Op) :
    slack Q u (r • A) = r * slack Q u A := by
  simp only [slack,tr_real_scale,Matrix.smul_mul]
  ring
theorem dual_cross {F W Q : Op} (hf : F.IsHermitian)
    (hw : W.IsHermitian) (hq : Q.IsHermitian) (u : ℝ) :
    slack Q u (W*F) = slack Q u (F*W) := by
  have h : star (F*W*Q).trace = (W*F*Q).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,hq.eq,hw.eq,hf.eq,
      trace_mul_comm]
  rw [slack,slack,trace_mul_comm W F,← h,Complex.star_def,Complex.conj_re]

theorem bp_deform {W : Op} (hw : BP W) {J : Mat} (hj : J.IsHermitian) (r : ℝ) :
    let F := J ⊗ₖ (1:Mat)
    BP (W + r • (F*W+W*F) + (r^2) • (F*W*F)) := by
  dsimp only
  have h := bp_action hw (1+r • J) 1
  have e : ((1+r • J) ⊗ₖ (1:Mat))ᴴ = (1+r • J) ⊗ₖ (1:Mat) := by
    rw [conjTranspose_kronecker,conjTranspose_add,conjTranspose_smul,star_trivial,hj.eq,
      conjTranspose_one]
  rw [e,Matrix.add_kronecker,Matrix.smul_kronecker,Matrix.one_kronecker_one] at h
  simpa only [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,sq,add_assoc,add_comm,add_left_comm] using h

theorem stationary {k : ℕ} {W Q : Op} (h : MaxPair k W Q) {J : Mat}
    (hj : J.IsHermitian) :
    slack Q (W*Q).trace.re ((J ⊗ₖ (1:Mat))*W) = 0 := by
  let F := J ⊗ₖ (1:Mat)
  let u := (W*Q).trace.re
  have hf : F.IsHermitian := by
    unfold IsHermitian F
    rw [conjTranspose_kronecker,hj.eq,conjTranspose_one]
  have p : BP (F*W*F) := by
    rw [show F*W*F=Fᴴ*W*F by rw [hf.eq]]
    exact bp_action h.1.1 _ _
  have hp : 0 ≤ slack Q u (F*W*F) := sub_nonneg.mpr (multiplier h p)
  have w0 : slack Q u W = 0 := by
    simp [slack,h.1.2,u]
  have he := dual_cross hf h.1.1.1 h.2.1.1 u
  have e : slack Q u (F*W)^2 ≤ slack Q u (F*W*F)*0 := by
    refine disc_pos hp ?_
    intro r
    have hr : 0 ≤ slack Q u (W+r • (F*W+W*F)+(r^2) • (F*W*F)) :=
      sub_nonneg.mpr (multiplier h (bp_deform h.1.1 hj r))
    rw [slack_add,slack_add,slack_scale,slack_scale,slack_add,he,w0] at hr
    linarith only [hr]
  rw [mul_zero] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))

end
end Wave.Witness

#print axioms Wave.Witness.stationary
