import Fourth
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def model (U : Matrix ι ι ℂ) (s : ι → ℝ) :=
  U * diagonal (fun i => (s i:ℂ)) * Uᴴ
def ortho (U : Matrix ι ι ℂ) : Prop := Uᴴ * U = 1 ∧ U*Uᴴ = 1
def colV (U : Matrix ι ι ℂ) (i : ι) := fun a => U a i
theorem standard {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    ortho (h.eigenvectorUnitary:Matrix ι ι ℂ) ∧
    A = model h.eigenvectorUnitary h.eigenvalues :=
  ⟨⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩,h.spectral_theorem⟩

theorem ortho_col {U : Matrix ι ι ℂ} (hu : ortho U) (i j : ι) :
    star (colV U i) ⬝ᵥ colV U j = if i=j then 1 else 0 := by
  have h := congrFun (congrFun hu.1 i) j
  simpa [Matrix.mul_apply,dotProduct,colV,Matrix.one_apply] using h

theorem unit_col {U : Matrix ι ι ℂ} (hu : ortho U) (i : ι) :
    star (colV U i) ⬝ᵥ colV U i = 1 := by simpa using ortho_col hu i i

theorem model_herm (U : Matrix ι ι ℂ) (s : ι → ℝ) : (model U s).IsHermitian := by
  have e : (diagonal (fun i => (s i:ℂ))).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    by_cases h : i = j
    · subst i; simp
    · simp [h,Ne.symm h]
  unfold IsHermitian model
  simp only [conjTranspose_mul,e.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem diag_model {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) :
    Uᴴ * model U s * U = diagonal (fun i => (s i:ℂ)) := by
  rw [model,← Matrix.mul_assoc,← Matrix.mul_assoc,hu.1,one_mul,Matrix.mul_assoc,hu.1,mul_one]

theorem model_mul {U : Matrix ι ι ℂ} (hu : ortho U) (s t : ι → ℝ) :
    model U s * model U t = model U (fun i => s i*t i) := by
  simp only [model,Complex.ofReal_mul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) Uᴴ U,hu.1,mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

theorem model_trace {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) :
    (model U s).trace = ↑(∑ i, s i) := by
  rw [model,trace_mul_cycle,hu.1,one_mul,trace_diagonal,Complex.ofReal_sum]

theorem model_energy {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) :
    (tsq (model U s)).re = ∑ i, s i ^ 2 := by
  rw [tsq,model_mul hu,model_trace hu,Complex.ofReal_re]
  simp only [sq]

theorem model_fourth {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) :
    (tr4 (model U s)).re = ∑ i, s i ^ 4 := by
  rw [tr4,model_mul hu,model_mul hu,model_trace hu,Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem form_col (U A : Matrix ι ι ℂ) (i : ι) :
    star (colV U i) ⬝ᵥ A *ᵥ colV U i = (Uᴴ*A*U) i i := by
  rw [Matrix.mul_assoc]
  simp only [colV,dotProduct,Pi.star_apply,Matrix.mulVec,Matrix.mul_apply,conjTranspose_apply]
theorem model_col {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) (i : ι) :
    star (colV U i) ⬝ᵥ model U s *ᵥ colV U i = (s i:ℂ) := by
  rw [form_col,diag_model hu,diagonal_apply_eq]

theorem model_eigen {U : Matrix ι ι ℂ} (hu : ortho U) (s : ι → ℝ) (i : ι) :
    model U s *ᵥ colV U i = (s i:ℂ) • colV U i := by
  have h : model U s * U = U * diagonal (fun j => (s j:ℂ)) := by
    rw [model,Matrix.mul_assoc,hu.1,mul_one]
  funext j
  change (model U s * U) j i = _
  rw [h,mul_diagonal]
  simp only [colV,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem form_model {U : Matrix ι ι ℂ} (s : ι → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ model U s *ᵥ v).re = ∑ i, s i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  have e : star (Uᴴ *ᵥ v) = star v ᵥ* U := by rw [Matrix.star_mulVec,conjTranspose_conjTranspose]
  rw [model,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← e]
  simp only [dotProduct,Pi.star_apply,Matrix.mulVec_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_comm (star _),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re]


end
end Wave.Witness

#print axioms Wave.Witness.model_energy
#print axioms Wave.Witness.form_model
