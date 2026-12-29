import BoxEffect
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

/-- Maximise over normal block-positive witnesses for one fixed effect. -/
def Best (W R : Op) := Normal W ∧ R.IsHermitian ∧
  ∀ A : Op, Normal A → (A*R).trace.re ≤ (W*R).trace.re

theorem attain {W R : Op} (hw : Normal W) (hr : R.IsHermitian) :
    ∃ A : Op, Best A R ∧ (W*R).trace.re ≤ (A*R).trace.re := by
  have hc : Continuous fun A : Op => (A*R).trace.re :=
    Complex.continuous_re.comp (ctrace.comp (continuous_id.mul continuous_const))
  obtain ⟨A,ha,hh⟩ := compact_normal.exists_isMaxOn ⟨W,hw⟩ hc.continuousOn
  exact ⟨A,⟨ha,hr,fun _ hb => hh hb⟩,hh hw⟩

theorem Best.flip {W R : Op} (h : Best W R) : Best (turn W) (turn R) := by
  refine ⟨normal_turn h.1,IsHermitian.ext fun _ _ => h.2.1.apply _ _,?_⟩
  intro A ha
  have e := h.2.2 _ (normal_turn ha)
  rw [← turn_mul,turn_trace]
  rw [← turn_trace (turn A*R),turn_mul,turn_twice] at e
  exact e

theorem fixed_multiplier {W Q A : Op} (h : Best W Q) (ha : BP A) :
    (A*Q).trace.re ≤ A.trace.re * (W*Q).trace.re := by
  have ht := (Complex.nonneg_iff.mp (marg_pos ha).trace_nonneg).1
  rw [marg_trace] at ht
  rcases ht.eq_or_lt with ht|ht
  · rw [bp_zero ha ht.symm]
    simp
  let r := A.trace.re⁻¹
  have hr : 0 < r := inv_pos.mpr ht
  have e : Normal (r • A) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold IsHermitian
      rw [conjTranspose_smul,star_trivial,ha.1.eq]
    · intro x y
      rw [Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg hr.le (ha.2 _ _)
    · rw [trace_smul,Complex.real_smul,realtrace _ ha.1]
      dsimp only [r]
      rw [Complex.ofReal_inv,inv_mul_cancel₀]
      exact_mod_cast ht.ne'
  have hm := h.2.2 _ e
  rw [Matrix.smul_mul,tr_real_scale] at hm
  exact (inv_mul_le_iff₀ ht).mp hm

theorem fixed_stationary {W Q : Op} (h : Best W Q) {J : Mat}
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
  have hp : 0 ≤ slack Q u (F*W*F) := sub_nonneg.mpr (fixed_multiplier h p)
  have w0 : slack Q u W = 0 := by
    simp [slack,h.1.2,u]
  have he := dual_cross hf h.1.1.1 h.2.1 u
  have e : slack Q u (F*W)^2 ≤ slack Q u (F*W*F)*0 := by
    refine disc_pos hp ?_
    intro r
    have hr : 0 ≤ slack Q u (W+r • (F*W+W*F)+(r^2) • (F*W*F)) :=
      sub_nonneg.mpr (fixed_multiplier h (bp_deform h.1.1 hj r))
    rw [slack_add,slack_add,slack_scale,slack_scale,slack_add,he,w0] at hr
    linarith only [hr]
  rw [mul_zero] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))


theorem fixed_row {W Q : Op} (hm : Best W Q) (x : Col) :
    wt (W*Q) x = wt W x * (W*Q).trace.re := by
  have h := fixed_stationary hm (ket_pos x).isHermitian
  rw [slack,trace_port,Matrix.mul_assoc,trace_port] at h
  exact (sub_eq_zero.mp h).symm

end
end Wave.Interval
#print axioms Wave.Interval.attain
#print axioms Wave.Interval.fixed_stationary
#print axioms Wave.Interval.fixed_row

