import PairCost
import PTBasis
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem dcoef (a b c : ℝ) (ht : a^2+b^2+c^2=1) :
    0 ≤ 1+2*a^2-2*a*b-2*a*c := by
  linarith only [ht,sq_nonneg a,sq_nonneg (a-b),sq_nonneg (a-c)]
theorem ocoef (a b c : ℝ) (ht : a^2+b^2+c^2=1) :
    0 ≤ 1-2*a*b := by linarith only [ht,sq_nonneg (a-b),sq_nonneg c]
theorem diag_real_form (W : Op) (s : I3 → ℝ) :
    (star (diagv s) ⬝ᵥ W *ᵥ diagv s).re = ∑ i, ∑ j, s i*s j*offElt W i j := by
  rw [← pt_involutive W,diag_formula,pt_involutive]
  rfl

theorem diag_low {W : Op} (h : Normal W) (s : I3 → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ht : (∑ i, s i ^ 2) = 1) :
    -1/2 ≤ (star (diagv s) ⬝ᵥ W *ᵥ diagv s).re := by
  rw [diag_real_form]
  have hd (i j : I3) := bp_diag h.1 i j
  have trace : ∑ i, ∑ j, diagElt W i j = 1 := by
    have e := congrArg Complex.re h.2
    simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,Complex.re_sum,Complex.one_re] at e
    exact e
  have hp (i j : I3) (e : i≠j) :=
    mul_nonneg (mul_nonneg (hs i) (hs j)) (pair_cost h.1 e)
  have he (i : I3) : offElt W i i = diagElt W i i := rfl
  rw [Fin.sum_univ_three] at ht
  have q1 : s 1^2+s 2^2+s 0^2=1 := by linarith only [ht]
  have q2 : s 2^2+s 0^2+s 1^2=1 := by linarith only [ht]
  have a := ocoef _ _ _ ht
  have b := ocoef _ _ _ q1
  have c := ocoef _ _ _ q2
  simp only [Fin.sum_univ_three] at trace
  simp only [Fin.sum_univ_three,he]
  rw [off_flip h.1.1 1 0,off_flip h.1.1 2 0,off_flip h.1.1 2 1]
  linarith only [trace,
    mul_nonneg (dcoef _ _ _ ht) (hd 0 0),mul_nonneg (dcoef _ _ _ q1) (hd 1 1),
    mul_nonneg (dcoef _ _ _ q2) (hd 2 2),
    mul_nonneg a (hd 0 1),mul_nonneg a (hd 1 0),
    mul_nonneg b (hd 1 2),mul_nonneg b (hd 2 1),
    mul_nonneg c (hd 0 2),mul_nonneg c (hd 2 0),
    hp 0 1 (by decide),hp 0 2 (by decide),hp 1 2 (by decide)]

theorem normal_floor {W : Op} (h : Normal W) (v : Vec) (hv : star v ⬝ᵥ v=1) :
    -1/2 ≤ (star v ⬝ᵥ W *ᵥ v).re := by
  obtain ⟨U,V,s,hu,hv',hs,_,ht,he⟩ := full_schmidt v
  rw [hv,Complex.one_re] at ht
  rw [he,quad_move]
  exact diag_low (normal_action h hu hv') s hs ht.symm
theorem sorted_floor {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ} (hw : Normal W)
    (h : Sorted W U e s) (i : Idx) : -1/2 ≤ s i := by
  have ht := normal_floor hw _ (unit_col h.un i)
  rwa [h.out,model_col h.un,Complex.ofReal_re] at ht

end
end Wave.Witness

#print axioms Wave.Witness.sorted_floor
