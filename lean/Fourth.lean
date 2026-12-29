import Loss
import TraceCon
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def localSq (W : Op) := (tsq (marg (W*W))).re
def penalty (W : Op) := (tsq (defect W)).re

theorem sq_trace_le (R : Op) (h : R.IsHermitian) :
    R.trace.re ^ 2 ≤ 9 * (tsq R).re := by
  let a := R.trace.re / 9
  have hs : (R - a • (1:Op)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sub,h.eq,conjTranspose_smul,star_trivial,conjTranspose_one]
  have he : 0 ≤ (tsq (R - a • (1:Op))).re := by
    unfold tsq
    nth_rw 2 [← hs.eq]
    exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1
  simp only [tsq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,trace_sub,Complex.sub_re,tr_real_scale,trace_one,
    Complex.natCast_re,Idx,I3,Fintype.card_prod,Fintype.card_fin] at he
  unfold tsq
  dsimp only [a] at he
  norm_num at he
  linarith only [he]

theorem rearr_lower {W : Op} (hw : W.IsHermitian) :
    purity W ^ 2 ≤ 9 * (tsq (rearr W)).re := by
  have h := sq_trace_le _ (rearr_h W)
  rw [rearr_trace hw] at h
  exact h

theorem avg_rhs {W : Op} (hw : Normal W) :
    (avg2 (fun x y => obs (measure (loss W) y) x * obs (measure (loss W) y) x)).re ≤
      2*(1-purity W)^2 + 2*penalty W := by
  have ht : (loss W).trace = ((1-purity W:ℝ):ℂ) := by
    rw [loss_trace hw.1.1,hw.2,one_pow,purity,Complex.ofReal_sub,Complex.ofReal_one,
        ← htr (square_h hw.1.1)]
  have he := purity_bound (loss_bp hw.1)
  rw [ht,Complex.ofReal_re] at he
  rw [avg2,obs_prod_sq,ht,← Complex.ofReal_mul,loss_first hw.1.1,loss_second hw.1.1,
    ← transpose_mul,trace_transpose,Complex.add_re,Complex.add_re,Complex.add_re,Complex.ofReal_re]
  unfold penalty tsq
  unfold purity at he ⊢
  linarith only [he]

theorem one_side {W : Op} (hw : Normal W) :
    10/9 * purity W ^ 2 + 2 * (localSq W - localSq (turn W)) -
      fourth W - fourth (rowPT W) ≤ (1-purity W)^2 + penalty W := by
  have h := (avg_ineq hw.1).trans (avg_rhs hw)
  have e : tsq W = (purity W:ℂ) := htr (square_h hw.1.1)
  rw [combine_lhs hw.1.1, e,← Complex.ofReal_mul] at h
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at h
  unfold fourth localSq
  rw [← turn_mul]
  linarith only [h,rearr_lower hw.1.1]
theorem two_sides {W : Op} (hw : Normal W) :
    10/9 * purity W ^ 2 - (1-purity W)^2 - (penalty W + penalty (turn W))/2 ≤
      fourth W + fourth (rowPT W) := by
  have ht := one_side (normal_turn hw)
  have e : turn (turn W) = W := by ext ⟨i,j⟩ ⟨k,l⟩; rfl
  have f : fourth (turn W) = fourth W := by rw [fourth,tr4_turn]; rfl
  have g : fourth (rowPT (turn W)) = fourth (rowPT W) := by rw [fourth,tr4_pt_turn]; rfl
  rw [e,purity_turn,f,g] at ht
  linarith only [one_side hw,ht]
def Cap (W : Op) (c : ℝ) :=
  penalty W ≤ (1-purity W)^2 - 2*c*max (1-purity W-c) 0

theorem fourth_bound {W : Op} (hw : Normal W) {c : ℝ}
    (h : Cap W c) (ht : Cap (turn W) c) :
    10/9 * purity W ^ 2 - 2*(1-purity W)^2 + 2*c*max (1-purity W-c) 0 ≤
      fourth W + fourth (rowPT W) := by
  unfold Cap at h ht
  rw [purity_turn] at ht
  linarith only [h,ht,two_sides hw]

end
end Wave.Witness

#print axioms Wave.Witness.two_sides
#print axioms Wave.Witness.fourth_bound
