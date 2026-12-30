import Wick
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def ker4 (A B C D : Mat) : ℂ :=
  frob A B * frob C D - (A * Bᴴ * C * Dᴴ).trace

def lin (x : Col) (P : I3 → Mat) : Mat := ∑ i, x i • P i

theorem ker_0 (x : Col) (P : I3 → Mat) (B C D : Mat) :
    ker4 (lin x P) B C D = ∑ i, x i * ker4 (P i) B C D := by
  simp only [lin,ker4,frob,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  all_goals exact Finset.sum_congr rfl fun _ _ => by ring

theorem ker_1 (x : Col) (P : I3 → Mat) (A C D : Mat) :
    ker4 A (lin x P) C D = ∑ i, star (x i) * ker4 A (P i) C D := by
  simp only [lin,ker4,frob,conjTranspose_sum,conjTranspose_smul,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  all_goals exact Finset.sum_congr rfl fun _ _ => by ring

theorem ker_2 (x : Col) (P : I3 → Mat) (A B D : Mat) :
    ker4 A B (lin x P) D = ∑ i, x i * ker4 A B (P i) D := by
  simp only [lin,ker4,frob,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  all_goals exact Finset.sum_congr rfl fun _ _ => by ring

theorem ker_3 (x : Col) (P : I3 → Mat) (A B C : Mat) :
    ker4 A B C (lin x P) = ∑ i, star (x i) * ker4 A B C (P i) := by
  simp only [lin,ker4,frob,conjTranspose_sum,conjTranspose_smul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  all_goals exact Finset.sum_congr rfl fun _ _ => by ring

theorem ker_lin (x : Col) (P Q R S : I3 → Mat) :
    ker4 (lin x P) (lin x Q) (lin x R) (lin x S) =
    ∑ i, ∑ j, ∑ k, ∑ l, mon i j k l x * ker4 (P i) (Q j) (R k) (S l) := by
  rw [ker_0]
  simp only [ker_1]
  simp only [ker_2]
  simp only [ker_3,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold mon
  ring

theorem av_ker (P Q R S : I3 → Mat) :
    av (fun x => ker4 (lin x P) (lin x Q) (lin x R) (lin x S)) =
    ∑ i, ∑ k, (ker4 (P i) (Q i) (R k) (S k) + ker4 (P i) (Q k) (R k) (S i)) := by
  simp only [ker_lin]
  exact av_four (fun i j k l => ker4 (P i) (Q j) (R k) (S l))

def layer (W : Op) (y : Col) (i : I3) := lin y (sliceA W i)

theorem squeeze_lin (W : Op) (x y : Col) :
    squeeze W (star x) y = lin x (layer W y) := by
  ext a b
  simp only [squeeze_ent,Pi.star_apply,star_star,lin,layer,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,sliceA,of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def avg2 (f : Col → Col → ℂ) := av (fun y => av (fun x => f x y))

def lhs4 (W : Op) (x y : Col) :=
  let C := squeeze W (star x) y
  ker4 C C C C

theorem ker_expand (W : Op) :
    avg2 (lhs4 W) =
      ∑ i, ∑ k, ∑ j, ∑ l,
        (ker4 (sliceA W i j) (sliceA W i j) (sliceA W k l) (sliceA W k l) +
         ker4 (sliceA W i j) (sliceA W i l) (sliceA W k l) (sliceA W k j) +
         (ker4 (sliceA W i j) (sliceA W k j) (sliceA W k l) (sliceA W i l) +
          ker4 (sliceA W i j) (sliceA W k l) (sliceA W k l) (sliceA W i j))) := by
  simp only [avg2,lhs4,squeeze_lin,av_ker,av_sum,av_add,layer,Finset.sum_add_distrib]

end
end Wave.Witness

#print axioms Wave.Witness.ker_expand
