import WickSums

/-! Swap the two qutrits to cancel the mixed second-order contractions. -/
noncomputable section
open Matrix
namespace Qutrit.Wick

def switch (W : Big) : Big := W.submatrix Prod.swap Prod.swap

@[simp] theorem twice_switch (W : Big) : switch (switch W) = W := rfl
@[simp] theorem switch_tr (W : Big) : (switch W).trace = W.trace := by
  exact (Equiv.prodComm T T).sum_comp fun i => W i i

theorem switch_mul (W U : Big) : switch W * switch U = switch (W*U) :=
  submatrix_mul_equiv W U Prod.swap (Equiv.prodComm T T) Prod.swap

theorem switch_a (W : Big) : marginalA (switch W) = marginalB W := by
  ext i j
  simp only [marginalA,Matrix.trace,diag_apply,switch,sub,of_apply,submatrix_apply,
    Prod.swap_prod_mk,marginalB,Matrix.sum_apply]

theorem switch_b (W : Big) : marginalB (switch W) = marginalA W := by
  rw [← switch_a,twice_switch]

theorem switch_block {W : Big} (h : BlockPositive W) : BlockPositive (switch W) := by
  refine ⟨h.1.submatrix _, fun u v => ?_⟩
  have he : ket u v = ket v u ∘ Prod.swap := by funext i; simp [ket,mul_comm]
  rw [he]
  have hs : switch W *ᵥ (ket v u ∘ Prod.swap) = (W *ᵥ ket v u) ∘ Prod.swap := by
    change W.submatrix Prod.swap (Equiv.prodComm T T) *ᵥ _ = _
    rw [submatrix_mulVec_equiv]
    rfl
  rw [hs]
  have hh : star (ket v u ∘ Prod.swap) ⬝ᵥ ((W *ᵥ ket v u) ∘ Prod.swap) =
      star (ket v u) ⬝ᵥ (W *ᵥ ket v u) :=
    (Equiv.prodComm T T).sum_comp fun i => star (ket v u i) * (W *ᵥ ket v u) i
  rw [hh]
  exact h.2 v u

theorem rev_switch (W : Big) : revA (switch W) = (switch (revA W))ᵀ := rfl

theorem switch_cube_rev (W : Big) :
    (revA (switch W)*revA (switch W)*revA (switch W)).trace =
      (revA W*revA W*revA W).trace := by
  rw [rev_switch,← transpose_mul,← transpose_mul,trace_transpose,
    ← Matrix.mul_assoc,switch_mul,switch_mul,switch_tr]

theorem sideA_trace (W : Big) :
    sideA W = (marginalA (W*W) * marginalA W).trace := by
  change _ = ∑ i, ∑ j, (sub (W * W) i j).trace * (sub W j i).trace
  simp only [sub_mul,Matrix.trace_sum,Finset.sum_mul,sideA]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sideB_trace (W : Big) :
    sideB W = (marginalB W * marginalB (W*W)).trace := by
  conv_rhs => rw [show marginalB (W*W) = ∑ i, sub (W*W) i i from rfl]
  simp only [sub_mul,Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_assoc, sideB]

theorem side_swap (W : Big) : sideA (switch W) = sideB W := by
  rw [sideA_trace,sideB_trace,switch_mul,switch_a,switch_a,trace_mul_comm]

theorem both_sum (W : Big) :
    both W = ∑ p : T × T, ∑ q : T × T,
      W (p.1,q.1) (p.2,q.2) * marginalB W q.2 q.1 * marginalA W p.2 p.1 := by
  rw [both]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [trace_mul_comm]
  change (sub W i j * marginalB W).trace * marginalA W j i = _
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
  rfl

theorem both_swap (W : Big) : both (switch W) = both W := by
  rw [both_sum,both_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [switch_a,switch_b]
  simp only [switch,submatrix_apply,Prod.swap_prod_mk]
  ring

#print axioms both_swap
#print axioms side_swap
end Qutrit.Wick
