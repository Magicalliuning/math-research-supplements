import WickRow

/-! Bounding the mixed moment in a basis that diagonalizes the first marginal.
The off-diagonal blocks are controlled by row_product. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.Wick

def diagBlocks (W : Big) (i : T) := sub W i i
def rowMoment (W : Big) (i : T) := (marginalB W * diagBlocks W i).trace.re

theorem swap_hs {W : Big} (hw : W.IsHermitian) (i j : T) :
    hs (sub W j i) = hs (sub W i j) := by
  rw [← sub_adj hw,hs,hs,frobenius_norm_conjTranspose]

theorem second_blocks {W : Big} (hw : W.IsHermitian) :
    (tr2 W).re =
      hs (diagBlocks W 0)+hs (diagBlocks W 1)+hs (diagBlocks W 2) +
      2*(hs (sub W 0 1)+hs (sub W 0 2)+hs (sub W 1 2)) := by
  have he (i j : T) : (sub W i j * sub W j i).trace.re = hs (sub W i j) := by
    rw [← sub_adj hw i j,U117.gram_trace,Complex.ofReal_re,hs]
  rw [tr2,trace_two]
  simp only [Complex.add_re,he,Fin.sum_univ_three,diagBlocks,
    swap_hs hw 0 1,swap_hs hw 0 2,swap_hs hw 1 2]
  ring

theorem tr_expand (A B : Small) :
    tr2 (A+B) = tr2 A + tr2 B + 2*(A*B).trace := by
  simp only [tr2,Matrix.add_mul, Matrix.mul_add, trace_add,trace_mul_comm B A]
  ring

theorem trace_diagonal {W : Big} {d : T → ℝ}
    (h : marginalA W = U117.diagR d) (i : T) :
    (diagBlocks W i).trace.re = d i := by
  change (marginalA W i i).re = _
  rw [h,U117.diagR,diagonal_apply_eq,Complex.ofReal_re]

theorem trace_orth {W : Big} {d : T → ℝ}
    (h : marginalA W = U117.diagR d) {i j : T} (hij : i ≠ j) :
    (sub W i j).trace = 0 := by
  change marginalA W i j = _
  rw [h,U117.diagR,diagonal_apply_ne _ hij]

theorem row0_relation {W : Big} (hw : BlockPositive W) :
    (tr2 (marginalB W)).re =
      2*rowMoment W 0 - hs (diagBlocks W 0) + hs (diagBlocks W 1 + diagBlocks W 2) := by
  let A := diagBlocks W 0
  let B := diagBlocks W 1 + diagBlocks W 2
  have he : marginalB W = A+B := by
    rw [marginalB, Fin.sum_univ_three,add_assoc]; rfl
  have hA : A.IsHermitian := (diagonal_pair hw 0).1
  have hB : B.IsHermitian := ((diagonal_pair hw 1).add (diagonal_pair hw 2)).1
  have hm : rowMoment W 0 = hs A + (A*B).trace.re := by
    change (marginalB W * A).trace.re = _
    rw [he,Matrix.add_mul,trace_add,Complex.add_re,hs_tr hA,trace_mul_comm B A]
  rw [he,tr_expand,hm]
  norm_num [tr2,Complex.mul_re,hs_tr hA,hs_tr hB]
  change hs A + hs B + 2*(A * B).trace.re = 2*(hs A + (A*B).trace.re) - hs A + hs B
  ring

theorem row0_lower {W : Big} (hw : BlockPositive W) (ht : W.trace = 1)
    {d : T → ℝ} (hd : marginalA W = U117.diagR d) :
    d 0^2 - ((1-(tr2 W).re)+(d 0^2+d 1^2+d 2^2)-(tr2 (marginalB W)).re)/2 ≤
      rowMoment W 0 := by
  have h1 := row_product hw 0 1
  have h2 := row_product hw 0 2
  have h3 := plane_trace hw 1 2
  rw [trace_orth hd (by decide : (1 : T) ≠ 2),norm_zero,zero_pow (by decide)] at h3
  have h4 := diag_frob (diagonal_pair hw 1)
  have h5 := diag_frob (diagonal_pair hw 2)
  have hsum : d 0+d 1+d 2 = 1 := by
    have h0 := congrArg Complex.re ht
    rw [trace_subsum,Fin.sum_univ_three,Complex.add_re,Complex.add_re,Complex.one_re] at h0
    rw [← trace_diagonal hd 0,← trace_diagonal hd 1,← trace_diagonal hd 2]
    exact h0
  have ha (i : T) : (sub W i i).trace.re = d i := trace_diagonal hd i
  rw [ha,ha] at h1 h2 h3
  rw [ha] at h4 h5
  rw [row0_relation hw,second_blocks hw.1]
  unfold diagBlocks
  linarith only [h1,h2,h3,h4,h5,congrArg (fun t => t^2) hsum]

theorem weight_formula {W : Big} {d : T → ℝ} (hd : marginalA W = U117.diagR d) :
    (both W).re = d 0*rowMoment W 0 + d 1*rowMoment W 1 + d 2*rowMoment W 2 := by
  have ht (i j : T) : (sub W j i).trace = U117.diagR d j i :=
    congrArg (fun A : Small => A j i) hd
  norm_num [both,ht,U117.diagR,diagonal_apply,Fin.sum_univ_three,rowMoment,diagBlocks]
  ring

theorem moment_sum (W : Big) :
    rowMoment W 0 + rowMoment W 1 + rowMoment W 2 = (tr2 (marginalB W)).re := by
  have he : marginalB W = diagBlocks W 0 + diagBlocks W 1 + diagBlocks W 2 := by
    rw [marginalB,Fin.sum_univ_three]; rfl
  unfold rowMoment tr2
  conv_rhs => rw [he]
  rw [he]
  simp only [Matrix.mul_add,trace_add,Complex.add_re]

#print axioms row0_lower
#print axioms weight_formula
end Qutrit.Wick
