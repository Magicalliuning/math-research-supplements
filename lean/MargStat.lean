import Stationary
import Chart
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem port_proj (x : Col) :
    port x * (port x)ᴴ = ket x ⊗ₖ (1:Mat) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [port,Matrix.mul_apply,ket,vecMulVec,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]

theorem trace_port (W : Op) (x : Col) :
    ((ket x ⊗ₖ (1:Mat))*W).trace.re = wt W x := by
  rw [← port_proj,wt,squeeze,Matrix.mul_assoc,trace_mul_comm]
theorem row_stationary {k : ℕ} {W Q : Op} (hm : MaxPair k W Q) (x : Col) :
    wt (W*Q) x = wt W x * (W*Q).trace.re := by
  have h := stationary hm (ket_pos x).isHermitian
  rw [slack,trace_port,Matrix.mul_assoc,trace_port] at h
  exact (sub_eq_zero.mp h).symm

theorem wt_mul_star (V : Op) (x : Col) : 0 ≤ wt (V*Vᴴ) x := by
  exact (Complex.nonneg_iff.mp ((posSemidef_self_mul_conjTranspose V).conjTranspose_mul_mul_same
    (port x)).trace_nonneg).1
theorem wt_star (V : Op) (x : Col) : wt Vᴴ x = wt V x := by
  have h : squeeze Vᴴ x x = (squeeze V x x)ᴴ := by
    rw [squeeze,squeeze,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [wt,h,trace_conjTranspose,Complex.star_def,Complex.conj_re]; rfl
theorem wt_smul (r : ℝ) (W : Op) (x : Col) : wt (r • W) x = r * wt W x := by
  rw [wt,squeeze,Matrix.mul_smul,Matrix.smul_mul,tr_real_scale]; rfl
theorem wt_sub (A B : Op) (x : Col) : wt (A-B) x = wt A x - wt B x := by
  rw [wt,squeeze,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]; rfl
theorem wt_id {x : Col} (hx : star x ⬝ᵥ x = 1) : wt (1:Op) x = 3 := by
  rw [← trace_port,mul_one,trace_kronecker,trace_one]
  have h : (ket x).trace = 1 := by
    simpa [ket,Matrix.trace,dotProduct,vecMulVec,mul_comm] using hx
  rw [h]
  norm_num [I3]

theorem wt_schwarz (V : Op) {x : Col} (hx : star x ⬝ᵥ x = 1) :
    wt V x ^ 2 ≤ 3 * wt (V*Vᴴ) x := by
  let r := wt V x / 3
  have h := wt_mul_star ((r • (1:Op))-V) x
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,mul_one,one_mul] at h
  simp only [wt_sub,wt_smul,wt_star,wt_id hx] at h
  dsimp only [r] at h
  linarith only [h]

theorem unit_penalty {k : ℕ} {W Q : Op} (hm : MaxPair k W Q) {x : Col}
    (hx : star x ⬝ᵥ x = 1) :
    (2 * (W*Q).trace.re - 1)^2 * (wt W x)^2 ≤ 3 * wt (W*W) x := by
  let R := (2:ℝ) • Q - 1
  have hr : R * Rᴴ = 1 := by
    dsimp only [R]
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hm.2.1.1.eq,conjTranspose_one,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,hm.2.1.2.1,one_mul,mul_one]
    module
  have eq : W*R*(W*R)ᴴ = W*W := by
    rw [conjTranspose_mul,hm.1.1.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc W R Rᴴ,hr,mul_one]
  have hp := wt_schwarz (W*R) hx
  rw [eq] at hp
  have hh : wt (W*R) x = (2 * (W*Q).trace.re-1)*wt W x := by
    dsimp only [R]
    rw [Matrix.mul_sub,Matrix.mul_smul,mul_one,wt_sub,wt_smul,row_stationary hm]
    ring
  rw [hh,mul_pow] at hp
  exact hp

end
end Wave.Witness

#print axioms Wave.Witness.unit_penalty
