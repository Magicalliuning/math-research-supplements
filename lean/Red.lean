import Alternating
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
theorem oriented (A B : I3 → I3 → ℂ) :
    (∑ d, (A (up d) (dn d) - A (dn d) (up d)) *
      star (B (up d) (dn d) - B (dn d) (up d))) =
    ∑ r, ∑ s, A r s * (star (B r s) - star (B s r)) := by
  simp only [Fin.sum_univ_three,u0,u1,u2,d0,d1,d2,star_sub]
  ring

theorem expand_red (T : Alt3) (i j : Idx) :
    red (sliceT T) i j =
    ∑ k, ∑ l, ∑ r, ∑ s, T i (k,r) (l,s) *
      (star (T j (k,r) (l,s)) - star (T j (k,s) (l,r))) := by
  simp only [red,of_apply,mred,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    sliceT,Prod.mk.eta]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact oriented (fun r s => T i (k,r) (l,s)) (fun r s => T j (k,r) (l,s))

theorem pairs_flip (f : I3 → I3 → I3 → I3 → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
    ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have e := Finset.sum_comm (s:=Finset.univ (α:=Idx)) (t:=Finset.univ (α:=Idx))
    (f:=fun a b => f a.1 a.2 b.1 b.2)
  simpa only [Fintype.sum_prod_type] using e

theorem both_red {T : Alt3} (h : Skew T) (i j : Idx) :
    (red (sliceT T) + turn (red (sliceT (swapT T)))) i j =
      2 * (∑ a : Idx, ∑ b : Idx, T i a b * star (T j a b)) := by
  have ex (f : Idx → Idx → ℂ) : (∑ a,∑ b, f a b) =
      ∑ k,∑ l,∑ r,∑ s, f (k,r) (l,s) := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Matrix.add_apply,turn,of_apply,expand_red,expand_red,ex (fun a b => T i a b * star (T j a b))]
  conv_lhs =>
    rhs
    rw [pairs_flip]
  simp only [swapT,Prod.swap_swap,Prod.swap_prod_mk,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [h.tail j (k,s) (l,r),star_neg]
  ring
end
end Wave.Cube
#print axioms Wave.Cube.both_red

