import WickTraces
/-! Identifying the trace contractions using block multiplication. -/
noncomputable section
open Matrix
namespace Qutrit.Wick

def revA (W : Big) : Big := Matrix.of fun i j => W (j.1,i.2) (i.1,j.2)

theorem sub_revA (W : Big) (i j : T) : sub (revA W) i j = sub W j i := rfl

theorem sub_mul (W U : Big) (i j : T) :
    sub (W*U) i j = ∑ k, sub W i k * sub U k j := by
  ext a b
  simp only [sub, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem trace_subsum (W : Big) : W.trace = ∑ i, (sub W i i).trace :=
  (marginalA_trace W).symm

theorem trace_two (W U : Big) : (W*U).trace =
    ∑ i, ∑ j, (sub W i j * sub U j i).trace := by
  rw [trace_subsum]
  simp only [sub_mul, Matrix.trace_sum]

theorem trace_three (W U V : Big) : (W*U*V).trace =
    ∑ i, ∑ j, ∑ k, (sub W i j * sub U j k * sub V k i).trace := by
  rw [trace_two]
  simp only [sub_mul, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem trace_three_reverse (W : Big) : (revA W*revA W*revA W).trace =
    ∑ i, ∑ j, ∑ k, (sub W i j * sub W k i * sub W j k).trace := by
  rw [trace_three,Finset.sum_comm]
  simp only [sub_revA]

def sideA (W : Big) : ℂ := ∑ i, ∑ j, ∑ k,
  (sub W i j * sub W j k).trace * (sub W k i).trace

def sideB (W : Big) : ℂ := ∑ i, ∑ j,
  (marginalB W * sub W i j * sub W j i).trace

def both (W : Big) : ℂ := ∑ i, ∑ j,
  (marginalB W * sub W i j).trace * (sub W j i).trace

theorem expand_second (W : Big) :
    moment (fun v => (slice W v).trace * (slice W v * slice W v).trace) =
      W.trace*(marginalA W * marginalA W).trace + W.trace*(W*W).trace +
      2*both W + 2*sideB W := by
  have he : (marginalA W * marginalA W).trace = ∑ i, ∑ j,
      (sub W i j).trace * (sub W j i).trace := by
    simp only [Matrix.trace,diag_apply,marginalA,of_apply,Matrix.mul_apply]
  rw [second_contraction,he,trace_two]
  simp only [cross3, marginalB_trace,Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, (marginalB W * sub W j i).trace * (sub W i j).trace) = both W :=
    Finset.sum_comm
  have h2 : (∑ i, ∑ j, (marginalB W * sub W j i * sub W i j).trace) = sideB W :=
    Finset.sum_comm
  rw [h1,h2]
  unfold sideB both
  simp only [← Finset.mul_sum, mul_assoc]
  ring

theorem expand_third (W : Big) :
    moment (fun v => (slice W v * slice W v * slice W v).trace) =
      (marginalA W * marginalA W * marginalA W).trace +
      3*sideA W + (W*W*W).trace + (revA W*revA W*revA W).trace := by
  have he : (marginalA W * marginalA W * marginalA W).trace = ∑ i, ∑ j, ∑ k,
      (sub W i j).trace * (sub W j k).trace * (sub W k i).trace := by
    simp only [Matrix.trace,diag_apply,marginalA,of_apply,Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [third_contraction,he,trace_three,trace_three_reverse]
  simp only [cross3,Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, ∑ k, (sub W i j).trace * (sub W j k * sub W k i).trace) = sideA W := by
    unfold sideA
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : (∑ i, ∑ j, ∑ k, (sub W i j * sub W k i).trace * (sub W j k).trace) = sideA W := by
    symm
    unfold sideA
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (fun z => z * _) (Matrix.trace_mul_comm _ _)
  rw [h1,h2]
  unfold sideA
  ring

#print axioms expand_second
#print axioms expand_third
end Qutrit.Wick
