import UnitSchmidt
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem pt_bilinear (A B : Op) :
    (rowPT A * B).trace = (A * rowPT B).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,rowPT,of_apply]
  rw [swap13]

theorem purity_pt (W : Op) : purity (rowPT W) = purity W := by
  rw [purity,pt_bilinear,pt_involutive]; rfl
theorem bp_pt {W : Op} (h : BP W) : BP (rowPT W) := by
  refine ⟨pt_hermitian h.1,?_⟩
  intro x y
  rw [← trace_form,pt_bilinear,tensor_ket_pt,trace_form]
  exact h.2 _ _
theorem normal_pt {W : Op} (h : Normal W) : Normal (rowPT W) :=
  ⟨bp_pt h.1,(trace_pt W).trans h.2⟩

theorem conj_ortho {U : Mat} (hu : ortho U) : ortho (Uᴴ)ᵀ := by
  apply ortho_of_cols
  rw [← show (Uᴴᴴ)ᵀ = ((Uᴴ)ᵀ)ᴴ from rfl,conjTranspose_conjTranspose,
        ← Matrix.transpose_mul,hu.1,transpose_one]
theorem carrier_ortho {U V : Mat} (hu : ortho U) (hv : ortho V) :
    ortho (carrier U V) := kron_ortho (conj_ortho hu) hv
theorem normal_action {W : Op} (h : Normal W) {U V : Mat} (hu : ortho U) (hv : ortho V) :
    Normal ((U ⊗ₖ V)ᴴ * W * (U ⊗ₖ V)) :=
  ⟨bp_action h.1 _ _,(ortho_trace (kron_ortho hu hv) W).trans h.2⟩

theorem movepair {L : Op} (hl : ortho L) (W Q : Op) :
    (Lᴴ*W*L)*(Lᴴ*Q*L) = Lᴴ*(W*Q)*L := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ L Lᴴ,hl.2,mul_one,
    Matrix.mul_assoc Lᴴ W Q]

theorem proj_action {k : ℕ} {Q L : Op} (h : Proj k Q) (hl : ortho L) :
    Proj k (Lᴴ*Q*L) := by
  refine ⟨?_,by rw [movepair hl,h.2.1],(ortho_trace hl Q).trans h.2.2⟩
  unfold IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.1.eq,Matrix.mul_assoc]

theorem quad_move {ι : Type} [Fintype ι] (U A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) = star x ⬝ᵥ (Uᴴ*A*U) *ᵥ x := by
  rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.star_mulVec,← dotProduct_mulVec]

end
end Wave.Witness

#print axioms Wave.Witness.normal_pt
