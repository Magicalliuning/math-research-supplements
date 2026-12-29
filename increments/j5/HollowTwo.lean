import BalancedPair

/-! Simultaneous row orthogonality in the remaining 2×3 plane.
A traceless complex 2×2 matrix can be made hollow by a single unitary.
Only its Hermitian part needs to be diagonalized. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate Real
namespace Qutrit.U171
open U117 U711

theorem phase_choice (z : ℂ) : ∃ c : ℂ, star c * c = 1 ∧ star (z*c) = z*c := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  let r : ℂ := (‖z‖ : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hs : star r = r := Complex.conj_ofReal _
  have he : z * star z = r*r := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,sq,
      Complex.ofReal_mul]
  refine ⟨star z/r,?_,?_⟩
  · rw [star_div₀,star_star,hs,div_mul_div_comm,he,div_self (mul_ne_zero hr hr)]
  · rw [← mul_div_assoc,he,mul_div_cancel_right₀ _ hr,hs]

theorem diag_real_part (D : Axis) :
    ∃ U : Axis, IsFrame U ∧
      (Uᴴ*D*U) 1 0 = -star ((Uᴴ*D*U) 0 1) := by
  let H := D + Dᴴ
  have hh : H.IsHermitian := by
    rw [IsHermitian,show H = D+Dᴴ from rfl,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  let U : Axis := hh.eigenvectorUnitary
  have hu : IsFrame U := ⟨hh.eigenvectorUnitary.property.1,hh.eigenvectorUnitary.property.2⟩
  have hd : Uᴴ * H * U = diagR hh.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose] using!
      hh.conjStarAlgAut_star_eigenvectorUnitary
  have he : Uᴴ * H * U = Uᴴ*D*U + (Uᴴ*D*U)ᴴ := by
    simp only [H,Matrix.mul_add,Matrix.add_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he] at hd
  have h0 := congrArg (fun T : Axis => T 1 0) hd
  rw [Matrix.add_apply,conjTranspose_apply,diagR,diagonal_apply_ne _ (by decide)] at h0
  exact ⟨U,hu,eq_neg_of_add_eq_zero_left h0⟩

def turn (c : ℂ) : Axis :=
  (Schmidt.half : ℝ) • !![(1:ℂ),1;c,-c]

theorem turn_iso {c : ℂ} (h : star c*c = 1) : IsFrame (turn c) := by
  have h1 : (turn c)ᴴ * turn c = 1 := by
    let B : Axis := !![(1:ℂ),1;c,-c]
    have hh : Bᴴ * B = (2 : ℂ) • (1 : Axis) := by
      change conj c*c = _ at h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B,Matrix.mul_apply,Fin.sum_univ_two,h,one_apply] <;> ring
    change (Schmidt.half • B)ᴴ * (Schmidt.half • B) = _
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← sq,Schmidt.half_sq,hh]
    ext i j
    simp [Complex.real_smul]
  exact ⟨h1,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1⟩

theorem hollow (M : Axis) (ht : M.trace = 0) :
    ∃ U : Axis, IsFrame U ∧ ∀ i, (Uᴴ*M*U) i i = 0 := by
  obtain ⟨V,hv,he⟩ := diag_real_part M
  let D := Vᴴ*M*V
  have hd : D 0 0+D 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    unfold D
    rw [trace_mul_cycle,hv.2,one_mul,ht]
  obtain ⟨c,hc,hz⟩ := phase_choice (D 0 1)
  let F := turn c
  have hf : IsFrame F := turn_iso hc
  have h1 : (V*F)ᴴ*(V*F) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv.1,one_mul,hf.1]
  have hs : star c * D 1 0 = -(D 0 1*c) := by
    change D 1 0 = -star (D 0 1) at he
    rw [he,mul_neg,← star_mul,hz]
  have hdc : star c * (D 1 1 * c) = D 1 1 := by
    rw [mul_left_comm,hc,mul_one]
  have ht0 : (Fᴴ*D*F) 0 0 = 0 := by
    rw [Matrix.mul_assoc]
    have hF : F 0 0 = Schmidt.half • (1:ℂ) := rfl
    have hC : F 1 0 = Schmidt.half • c := rfl
    simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,hF,hC,
      Complex.real_smul,star_mul,show star (Schmidt.half : ℂ) = (Schmidt.half : ℂ) from Complex.conj_ofReal _,star_one]
    linear_combination (Schmidt.half : ℂ)^2 * (hd+hs+hdc)
  refine ⟨V*F,⟨h1,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1⟩,?_⟩
  have he' : (V*F)ᴴ*M*(V*F) = Fᴴ*D*F := by
    unfold D; simp only [conjTranspose_mul,Matrix.mul_assoc]
  have htr : (Fᴴ*D*F).trace = 0 := by
    rw [← he',trace_mul_cycle,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1,one_mul,ht]
  rw [Matrix.trace_fin_two,ht0,zero_add] at htr
  intro i
  rw [he']
  fin_cases i
  · exact ht0
  · exact htr

def twoCols (x : PlaneVec) := Matrix.of fun (j : Fin 3) (i : Fin 2) => x (i,j)

def OrthFibers (x y : PlaneVec) : Prop :=
  ∀ i, star (fiber x i) ⬝ᵥ fiber y i = 0

theorem same_basis {x y : PlaneVec} (h : U711.Pair x y) :
    ∃ U : Axis, IsFrame U ∧ OrthFibers (Zeta2.move U x) (Zeta2.move U y) := by
  have he : ((twoCols x)ᴴ*twoCols y).trace = 0 := by
    rw [← h.orth]
    simp [Matrix.trace,Matrix.mul_apply,twoCols,dotProduct,Fintype.sum_prod_type]
  obtain ⟨V,hv,hh⟩ := hollow _ he
  have ht (z : PlaneVec) (i : Fin 2) :
      fiber (Zeta2.move Vᵀ z) i = twoCols z *ᵥ V.col i := by
    funext j
    rw [fiber,Zeta2.slice,Zeta2.move_apply]
    simp [twoCols,mulVec,dotProduct,mul_comm]
  refine ⟨Vᵀ,transpose_iso hv,fun i => ?_⟩
  rw [ht,ht,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  have hc (A : Axis) : star (V.col i) ⬝ᵥ (A *ᵥ V.col i) = (Vᴴ * A * V) i i := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply,dotProduct,mulVec]
  rw [hc,hh]

#print axioms hollow
#print axioms same_basis
end Qutrit.U171
