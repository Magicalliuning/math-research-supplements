import Endpoint

noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
variable {X : State A B} {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

def op1 (v w : B → ℂ) := vecMulVec v (star w)

omit [DecidableEq B] in
theorem normalized (v : B → ℂ) (hv : v ≠ 0) :
    Projection ((star v ⬝ᵥ v)⁻¹ • op1 v v) := by
  have hn : star v ⬝ᵥ v ≠ 0 := mt dotProduct_star_self_eq_zero.mp hv
  have hs : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
  constructor
  · simp only [op1, conjTranspose_smul, star_inv₀, hs, conjTranspose_vecMulVec, star_star]
  · rw [Matrix.smul_mul, Matrix.mul_smul, op1, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      inv_smul_smul₀ hn]

omit [DecidableEq B] [Fintype A] in
theorem op_zero {M : Matrix A B ℂ} {v : B → ℂ} (hv : v ≠ 0) :
    M * op1 v v = 0 ↔ M *ᵥ v = 0 := by
  rw [op1, mul_vecMulVec]
  constructor
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
    intro h
    funext i
    exact (mul_eq_zero.mp (show (M *ᵥ v) i * star (v k) = 0 from
      Matrix.ext_iff.mpr h i k)).resolve_right (star_ne_zero.mpr hk)
  · intro h
    simp [h]

theorem ker_forward (h : Opt X L q) (v : Label × B → ℂ) (hx : X *ᵥ v = 0) :
    insert (read X) *ᵥ v = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (star v ⬝ᵥ v)⁻¹ ≠ 0 := inv_ne_zero (mt dotProduct_star_self_eq_zero.mp hv)
  have e := null_input h _ (normalized v hv) (by rw [Matrix.mul_smul,(op_zero hv).mpr hx,smul_zero])
  rw [Matrix.mul_smul] at e
  exact (op_zero hv).mp ((smul_eq_zero.mp e).resolve_left hn)

theorem diag_vanish (h : Opt X L q) (v : Label × B → ℂ) (hy : insert (read X) *ᵥ v = 0) :
    read (X * op1 v v) = 0 := by
  by_cases hv : v = 0
  · ext a b; simp [hv,op1,read]
  have hn : (star v ⬝ᵥ v)⁻¹ ≠ 0 := inv_ne_zero (mt dotProduct_star_self_eq_zero.mp hv)
  have e := null_output h _ (normalized v hv) (by rw [Matrix.mul_smul,(op_zero hv).mpr hy,smul_zero])
  rw [Matrix.mul_smul, read_smul] at e
  exact (smul_eq_zero.mp e).resolve_left hn

theorem cross_vanish (h : Opt X L q) (v w : Label × B → ℂ)
    (hv : insert (read X) *ᵥ v = 0) (hw : insert (read X) *ᵥ w = 0) :
    read (X * op1 v w) = 0 := by
  have hh (z : ℂ) := diag_vanish h (v + z • w)
    (by rw [mulVec_add, mulVec_smul, hv, hw, smul_zero, add_zero])
  have he (z : ℂ) :
      star z • read (X * op1 v w) + z • read (X * op1 w v) = 0 := by
    have ha := hh z
    simp only [op1,star_add,star_smul,add_vecMulVec,vecMulVec_add,smul_vecMulVec,
      vecMulVec_smul,Matrix.mul_add,Matrix.mul_smul,read_add,read_smul] at ha
    change read (X * op1 v v) + z • read (X * op1 w v) +
      star z • (read (X * op1 v w) + z • read (X * op1 w w)) = 0 at ha
    rw [add_comm]
    simpa only [diag_vanish h v hv,diag_vanish h w hw,smul_zero,zero_add,add_zero] using ha
  have h1 := he 1
  simp only [star_one, one_smul] at h1
  have hi := he Complex.I
  rw [Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, ← smul_add] at hi
  have hh' := (smul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
  rw [neg_add_eq_zero.mp hh'] at h1
  ext i j
  rw [neg_add_eq_zero.mp hh']
  exact add_self_eq_zero.mp (Matrix.ext_iff.mpr h1 i j)

end Clone2.Bell
