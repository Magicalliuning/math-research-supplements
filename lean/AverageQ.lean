import Wick
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube


def obs (A : Mat) (x : Col) := x ⬝ᵥ A *ᵥ star x

theorem obs_expand (A B : Mat) (x : Col) :
    obs A x * obs B x = ∑ i, ∑ j, ∑ k, ∑ l, mon i j k l x * (A i j * B k l) := by
  have e (C : Mat) : obs C x = ∑ i, ∑ j, x i * (C i j * star (x j)) := by
    simp only [obs,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
  rw [e,e,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold mon
  ring
theorem av_obs (A B : Mat) :
    av (fun x => obs A x * obs B x) = A.trace * B.trace + (A*B).trace := by
  simp only [obs_expand]
  have h := av_four (fun i j k l => A i j * B k l)
  rw [h]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Finset.sum_add_distrib]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

def measure (D : Op) (y : Col) : Mat := Matrix.of fun i j => obs (sliceA D i j) y

theorem measure_eq (D : Op) (x y : Col) :
    obs (measure D y) x = tensorCol x y ⬝ᵥ D *ᵥ tensorCol (star x) (star y) := by
  simp only [obs,measure,dotProduct,Matrix.mulVec,Pi.star_apply,tensorCol,
    Fintype.sum_prod_type,sliceA,of_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => by ring
theorem measure_trace (D : Op) (y : Col) :
    (measure D y).trace = obs (marg (turn D)) y := by
  rw [← slice_sum]
  unfold measure
  simp only [Matrix.trace,diag_apply,of_apply,obs,Matrix.sum_mulVec,dotProduct_sum]

theorem av_sq_aux (D : Op) :
    av (fun y => (measure D y * measure D y).trace) =
      (marg D * marg D).trace + (D*D).trace := by
  have e (W : Op) : W.trace = ∑ i, (sliceA W i i).trace := by
    rw [← marg_trace W]
    rfl
  rw [e (D*D)]
  simp only [blocks_mul,trace_sum]
  unfold measure
  simp only [Matrix.trace,diag_apply,of_apply,Matrix.mul_apply,av_sum,av_obs,Finset.sum_add_distrib]
  rfl

end
end Wave.Witness

#print axioms Wave.Witness.av_sq_aux
