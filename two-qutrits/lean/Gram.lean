import AverageQ
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def rearr (W : Op) : Op := Matrix.of fun i j =>
  frob (sliceA W i.1 i.2) (sliceA W j.1 j.2)

def loss (W : Op) := marg W ⊗ₖ (marg W)ᵀ - rearr W

theorem obs_prod_sq (D : Op) :
    av (fun y => av (fun x => obs (measure D y) x * obs (measure D y) x)) =
      D.trace * D.trace + (marg (turn D)*marg (turn D)).trace +
       ((marg D*marg D).trace + (D*D).trace) := by
  simp only [av_obs,measure_trace,av_add,marg_trace,turn_trace,av_sq_aux]

theorem frob_swap (A B : Mat) : star (frob A B) = frob B A := by
  rw [frob,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rfl
theorem rearr_h (W : Op) : (rearr W).IsHermitian := by
  exact IsHermitian.ext fun _ _ => frob_swap _ _
theorem rearr_trace {W : Op} (hw : W.IsHermitian) :
    (rearr W).trace = (W*W).trace := by
  have ht : (W*W).trace = norm2 W := by rw [norm2,hw.eq]
  rw [ht]
  rw [by_slice]
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type]
  rfl
theorem loss_h {W : Op} (hw : W.IsHermitian) : (loss W).IsHermitian := by
  have h := marg_h hw
  apply IsHermitian.sub _ (rearr_h W)
  unfold IsHermitian
  rw [conjTranspose_kronecker,h.eq]
  have hh : (marg W)ᵀᴴ = (marg W)ᵀ := IsHermitian.ext fun i j => h.apply j i
  rw [hh]
theorem loss_first {W : Op} (hw : W.IsHermitian) :
    marg (loss W) = defect W := by
  ext i j
  have e : marg (loss W) i j =
      ∑ k, (marg W i j * marg W k k - frob (sliceA W i k) (sliceA W j k)) := rfl
  rw [e,Finset.sum_sub_distrib,← Finset.mul_sum,show (∑ k, marg W k k) = W.trace from marg_trace W,defect,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,split_marg hw,mul_comm]
theorem loss_second {W : Op} (hw : W.IsHermitian) :
    marg (turn (loss W)) = (defect W)ᵀ := by
  ext i j
  have e : marg (turn (loss W)) i j =
      ∑ k, (marg W k k * marg W j i - frob (sliceA W k i) (sliceA W k j)) := rfl
  rw [e,Finset.sum_sub_distrib,← Finset.sum_mul,show (∑ k, marg W k k) = W.trace from marg_trace W,transpose_apply,
      defect,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,split_marg hw]
  simp only [frob,slice_h hw,trace_mul_comm (sliceA W _ i)]

theorem loss_trace {W : Op} (hw : W.IsHermitian) :
    (loss W).trace = W.trace ^ 2 - (W*W).trace := by
  rw [← marg_trace,loss_first hw,defect_trace]

end
end Wave.Witness

#print axioms Wave.Witness.loss_second
