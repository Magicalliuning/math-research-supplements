import UnitSchmidt
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def diagElt (W : Op) (i j : I3) := (W (i,j) (i,j)).re
def offElt (W : Op) (i j : I3) := (W (i,i) (j,j)).re
theorem bp_diag {W : Op} (hw : BP W) (i j : I3) : 0 ≤ diagElt W i j := by
  have h := (squeeze_pos hw (Pi.single i 1))
  rw [squeeze_unit] at h
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i:=j))).1
theorem off_flip {W : Op} (h : W.IsHermitian) (i j : I3) :
    offElt W i j = offElt W j i := by
  have he := congrArg Complex.re (h.apply (i,i) (j,j))
  rw [Complex.star_def,Complex.conj_re] at he
  exact he.symm

theorem single_compl (i : I3) : (1-Matrix.single i i (1:ℂ)).PosSemidef := by
  have h : (Matrix.single i i (1:ℂ)).IsHermitian := by
    rw [IsHermitian,conjTranspose_single,star_one]
  exact project_pos (isHermitian_one.sub h) (compl_idem (by rw [single_mul_single_same,one_mul]))
theorem single_contract (i j : I3) : contract (Matrix.single j i (1:ℂ)) := by
  rw [contract,conjTranspose_single,star_one,single_mul_single_same,single_mul_single_same,one_mul]
  exact ⟨single_compl _,single_compl _⟩

theorem slice_congr (W : Op) (P : Mat) (i j : I3) :
    sliceA (((1:Mat) ⊗ₖ P)ᴴ * W * ((1:Mat) ⊗ₖ P)) i j = Pᴴ * sliceA W i j * P := by
  ext a b
  simp [sliceA,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]

theorem pair_cost {W : Op} (hw : BP W) {i j : I3} (h : i ≠ j) :
    0 ≤ diagElt W i i + diagElt W i j + 2*offElt W i j + diagElt W j i + diagElt W j j := by
  let P : Mat := Matrix.single i i 1 + Matrix.single j j 1
  let K : Mat := Matrix.single j i 1
  have hp : Pᴴ = P := by simp [P]
  have he : P*P=P := by
    unfold P
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,single_mul_single_same,single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h,single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
    simp
  have hk : P*K=K := by
    unfold P K
    rw [Matrix.add_mul,single_mul_single_same,single_mul_single_of_ne _ _ _ _ h,
      one_mul,zero_add]
  have hk' : K*P=K := by
    unfold P K
    rw [Matrix.mul_add,single_mul_single_same,single_mul_single_of_ne _ _ _ _ h,
      one_mul,add_zero]
  have e (M : Mat) : (Pᴴ*M*P).trace = M i i + M j j := by
    rw [hp,trace_mul_cycle,he,trace_mul_comm]
    simp [P,Matrix.mul_add,trace_mul_single]
  have e' (M : Mat) : (Pᴴ*M*P*K).trace = M i j := by
    rw [hp,Matrix.mul_assoc _ P K,hk,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,hk']
    simp [K,trace_mul_single]
  have hh := quad_wt (bp_action hw 1 P) (Pi.single i 1) (Pi.single j 1) (single_contract i j)
  change 0 ≤ _ + 2 * (_ * K).trace.re + _ at hh
  rw [wt,wt,squeeze_unit,squeeze_unit,squeeze_unit,slice_congr,slice_congr,slice_congr,
    e',e,e,Complex.add_re,Complex.add_re] at hh
  rw [add_assoc _ (diagElt W j i)]
  exact hh

end
end Wave.Witness

#print axioms Wave.Witness.pair_cost
