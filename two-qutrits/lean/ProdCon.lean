import Gram
import Quartic
import Red
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube


def tsq {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) := (A*A).trace

theorem tsq_sum {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    tsq A = ∑ i, ∑ j, A i j * A j i := by
  simp only [tsq,Matrix.trace,diag_apply,Matrix.mul_apply]

theorem switch23 (f : I3 → I3 → I3 → I3 → ℂ) :
    (∑ i, ∑ k, ∑ j, ∑ l, f i k j l) = ∑ i, ∑ j, ∑ k, ∑ l, f i k j l :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prod0 {W : Op} (hw : W.IsHermitian) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      frob (sliceA W i j) (sliceA W i j) * frob (sliceA W k l) (sliceA W k l)) =
       tsq W * tsq W := by
  have h : tsq W = ∑ i, ∑ j, frob (sliceA W i j) (sliceA W i j) := by
    have e : tsq W = norm2 W := by rw [norm2,hw.eq]; rfl
    rw [e,by_slice]
    rfl
  rw [switch23,h]
  symm
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem prod2 {W : Op} (hw : W.IsHermitian) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      frob (sliceA W i j) (sliceA W k j) * frob (sliceA W k l) (sliceA W i l)) =
       tsq (marg (W*W)) := by
  rw [tsq_sum]
  symm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [split_marg hw,split_marg hw,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem prod1 {W : Op} (hw : W.IsHermitian) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      frob (sliceA W i j) (sliceA W i l) * frob (sliceA W k l) (sliceA W k j)) =
       tsq (marg (W*W)) := by
  rw [pairs_flip,← prod2 hw,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [frob,slice_h hw]
  exact congrArg₂ (· * ·) (trace_mul_comm _ _) (trace_mul_comm _ _)

theorem prod3 (W : Op) :
    (∑ i, ∑ k, ∑ j, ∑ l,
      frob (sliceA W i j) (sliceA W k l) * frob (sliceA W k l) (sliceA W i j)) =
       tsq (rearr W) := by
  rw [switch23,tsq_sum]
  simp only [Fintype.sum_prod_type]
  rfl


end
end Wave.Witness

#print axioms Wave.Witness.prod1
