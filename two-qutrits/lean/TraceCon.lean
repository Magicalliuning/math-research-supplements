import ProdCon
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def chain4 (A B C D : Mat) : ℂ := (A*B*C*D).trace

theorem tsq_slices (V : Op) :
    tsq V = ∑ i, ∑ k, (sliceA V i k * sliceA V k i).trace := by
  rw [tsq,← marg_trace]
  change (∑ i, (sliceA (V*V) i i).trace) = _
  simp only [blocks_mul,trace_sum]
theorem tr4_slices (W : Op) :
    tr4 W = ∑ i, ∑ k, ∑ j, ∑ l,
      chain4 (sliceA W i j) (sliceA W j k) (sliceA W k l) (sliceA W l i) := by
  rw [show tr4 W = tsq (W*W) from rfl,tsq_slices]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [blocks_mul,blocks_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum,trace_sum,chain4,Matrix.mul_assoc]
theorem pt_slices (W : Op) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      chain4 (sliceA W i j) (sliceA W l i) (sliceA W k l) (sliceA W j k)) =
        tr4 (rowPT W) := by
  rw [pairs_flip,tr4_slices]
  rfl
theorem marg_turn_sum (W : Op) :
    marg (turn (W*W)) = ∑ i, ∑ j, sliceA W i j * sliceA W j i := by
  rw [← slice_sum]
  simp only [blocks_mul]
theorem marg_turn_pair (W : Op) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      chain4 (sliceA W i j) (sliceA W j i) (sliceA W k l) (sliceA W l k)) =
        tsq (marg (turn (W*W))) := by
  rw [switch23,tsq,marg_turn_sum,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,trace_sum,chain4,Matrix.mul_assoc]

theorem marg_turn_pair' (W : Op) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      chain4 (sliceA W i j) (sliceA W l k) (sliceA W k l) (sliceA W j i)) =
        tsq (marg (turn (W*W))) := by
  rw [pairs_flip,← marg_turn_pair]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  unfold chain4
  rw [trace_mul_comm (_*_*_),← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem combine_lhs {W : Op} (hw : W.IsHermitian) :
    avg2 (lhs4 W) = tsq W * tsq W + 2*tsq (marg (W*W)) + tsq (rearr W) -
      2*tsq (marg (turn (W*W))) - tr4 W - tr4 (rowPT W) := by
  have h (i j m n k l a b : I3) :
      ker4 (sliceA W i j) (sliceA W m n) (sliceA W k l) (sliceA W a b) =
      frob (sliceA W i j) (sliceA W m n) * frob (sliceA W k l) (sliceA W a b) -
      chain4 (sliceA W i j) (sliceA W n m) (sliceA W k l) (sliceA W b a) := by
    rw [ker4,slice_h hw,slice_h hw]
    rfl
  rw [ker_expand]
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [prod0 hw,prod1 hw,prod2 hw,prod3,marg_turn_pair,marg_turn_pair',pt_slices,← tr4_slices W]
  ring

end
end Wave.Witness

#print axioms Wave.Witness.combine_lhs
