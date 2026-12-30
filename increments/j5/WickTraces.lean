import WickBlocks

/-! Trace polynomials of the local 3×3 compression, with a finite
third-moment functional instead of an integral. -/
noncomputable section
open Matrix
namespace Qutrit.Wick

def marginalA (W : Big) : Small := Matrix.of fun i j => (sub W i j).trace
def marginalB (W : Big) : Small := ∑ i, sub W i i
def cross3 (A B D : Small) : ℂ :=
  A.trace*B.trace*D.trace + A.trace*(B*D).trace +
  (A*B).trace*D.trace + (A*D).trace*B.trace +
  (A*B*D).trace + (A*D*B).trace

theorem slice_trace (W : Big) (x : C) :
    (slice W x).trace = qform (marginalB W) x := by
  simp only [slice, marginalB, Matrix.trace, diag_apply, of_apply,
    qform,Matrix.sum_mulVec,dotProduct_sum]

theorem marginalA_trace (W : Big) : (marginalA W).trace = W.trace := by
  simp only [Matrix.trace,marginalA,sub,of_apply,diag_apply,Fintype.sum_prod_type]

theorem marginalB_trace (W : Big) : (marginalB W).trace = W.trace := by
  rw [marginalB,trace_sum]
  exact marginalA_trace W

theorem first_contraction (W : Big) :
    moment (fun v => (slice W v).trace^3) =
    W.trace^3 + 3*W.trace*(marginalB W * marginalB W).trace +
      2*(marginalB W * marginalB W * marginalB W).trace := by
  simp_rw [slice_trace,pow_succ,pow_zero,one_mul]
  rw [triple_eval,marginalB_trace]
  ring

theorem second_contraction (W : Big) :
    moment (fun v => (slice W v).trace * (slice W v * slice W v).trace) =
    ∑ i, ∑ j, cross3 (marginalB W) (sub W i j) (sub W j i) := by
  have he : (fun v => (slice W v).trace * (slice W v * slice W v).trace) =
      ∑ i, ∑ j, fun x => qform (marginalB W) x * qform (sub W i j) x * qform (sub W j i) x := by
    funext x
    rw [slice_trace]
    simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,slice,of_apply,
      Finset.mul_sum,Finset.sum_apply,mul_assoc]
  rw [he]
  simp only [map_sum,triple_eval,cross3]

theorem third_contraction (W : Big) :
    moment (fun v => (slice W v * slice W v * slice W v).trace) =
    ∑ i, ∑ j, ∑ k, cross3 (sub W i j) (sub W j k) (sub W k i) := by
  have he : (fun v => (slice W v * slice W v * slice W v).trace) =
      ∑ i, ∑ j, ∑ k, fun x => qform (sub W i j) x * qform (sub W j k) x * qform (sub W k i) x := by
    funext x
    simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,slice,of_apply,
      Finset.sum_mul,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [he]
  simp only [map_sum,triple_eval,cross3]

#print axioms first_contraction
#print axioms second_contraction
#print axioms third_contraction
end Qutrit.Wick
