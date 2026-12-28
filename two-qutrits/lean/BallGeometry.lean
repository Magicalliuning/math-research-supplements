import BallTransport
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem herm_scale {A : Op} (ha : A.IsHermitian) (s : ℝ) : (s • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul,star_trivial,ha.eq]

theorem energy_nn {A : Op} (ha : A.IsHermitian) : 0 ≤ purity A := by
  rw [purity_eq ha,norm_unroll]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_add (U V : Op) :
    purity (U+V)=purity U+purity V+2*(U*V).trace.re := by
  simp only [purity,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re,trace_mul_comm V U]
  ring

theorem energy_scale (a : ℝ) (X : Op) : purity (a • X) = a^2*purity X := by
  rw [purity,purity,Matrix.smul_mul,Matrix.mul_smul,tr_real_scale,tr_real_scale]
  ring

theorem trace_eye : (1:Op).trace.re=9 := by
  rw [trace_one,Fintype.card_prod,Fintype.card_fin]
  norm_num

theorem energy_eye : purity 1=9 := by rw [purity,mul_one,trace_eye]

/-- The closed Hermitian Frobenius ball of radius 1 at I is separable. -/
theorem unit_ball {E : Op} (he : E.IsHermitian) (hn : purity E ≤ 1) :
    Sep (1+E) := by
  have ht : 0 < (1+E).trace.re := by
    have h := energy_nn (isHermitian_one.add he)
    rw [energy_add,energy_eye,one_mul] at h
    rw [trace_add,Complex.add_re,trace_eye]
    linarith
  by_contra hx
  obtain ⟨W,hw,h⟩ := dual_separation (isHermitian_one.add he) ht hx
  have h0 := energy_nn (hw.1.1.add he)
  rw [energy_add] at h0
  rw [Matrix.mul_add,mul_one,trace_add,Complex.add_re,hw.2,Complex.one_re] at h
  linarith only [h0,hn,h,trace_normal hw]

theorem scaled_ball {E : Op} {s : ℝ} (hs : 0 ≤ s) (he : E.IsHermitian)
    (hn : purity E ≤ s^2) : Sep (s • (1:Op)+E) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    have e := zero_energy he (by simpa using hn)
    rw [e,add_zero]
    exact Sep.scale le_rfl sep_one
  have hh : purity (s⁻¹ • E) ≤ 1 := by
    rw [energy_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0<s^2),mul_one]
    exact hn
  have hx := Sep.scale hs (unit_ball (herm_scale he _) hh)
  rwa [smul_add,smul_inv_smul₀ h.ne'] at hx

/-- Either work in the full Hermitian space (b=0), or at fixed trace (b=1/9). -/
def mode (b : ℝ) := b=0 ∨ b=1/9
def slice (b : ℝ) (E : Op) := b * E.trace.re=0
def axis (b : ℝ) (W : Op) := W-b • (1:Op)
def centre (A W : Op) (b s : ℝ) := A+s • axis b W

/-- Squared distances in the Hermitian space are computed by Re tr(E²).
    At fixed trace the physical radius is sqrt(8/9) times s. -/
def Tangent (K : Op → Prop) (A C : Op) (b s : ℝ) : Prop :=
  0 ≤ s ∧ C.IsHermitian ∧ slice b (C-A) ∧ purity (C-A)=(1-b)*s^2 ∧
    ∀ E : Op, E.IsHermitian → slice b E → purity E ≤ (1-b)*s^2 → K (C+E)

theorem axis_herm {W : Op} (hw : W.IsHermitian) (b : ℝ) : (axis b W).IsHermitian :=
  hw.sub (herm_scale isHermitian_one _)

theorem axis_slice {b : ℝ} (hb : mode b) {W : Op} (hw : W.trace=1) (s : ℝ) :
    slice b (s • axis b W) := by
  rw [slice,tr_real_scale,axis,trace_sub,Complex.sub_re,hw,Complex.one_re,tr_real_scale,trace_eye]
  rcases hb with rfl|rfl <;> ring

theorem axis_sq {b : ℝ} (hb : mode b) {W : Op} (hw : W.trace=1) (hp : purity W=1) (s : ℝ) :
    purity (s • axis b W)=(1-b)*s^2 := by
  rw [energy_scale,axis,energy_sub,hp,energy_scale,energy_eye,Matrix.mul_smul,mul_one,
    tr_real_scale,hw,Complex.one_re]
  rcases hb with rfl|rfl <;> ring

theorem offset {b s : ℝ} {E : Op} (hb : mode b) (he : slice b E)
    (hn : purity E ≤ (1-b)*s^2) : purity (E-s • b • (1:Op)) ≤ s^2 := by
  rw [smul_smul,energy_sub,energy_scale,energy_eye,Matrix.mul_smul,mul_one,tr_real_scale]
  unfold slice at he
  rcases hb with rfl|rfl
  · linarith only [hn]
  · have h : E.trace.re=0 := by linarith
    rw [h]
    linarith only [hn]

end
end Wave.Contact
#print axioms Wave.Contact.unit_ball
#print axioms Wave.Contact.scaled_ball
#print axioms Wave.Contact.axis_sq
#print axioms Wave.Contact.offset

