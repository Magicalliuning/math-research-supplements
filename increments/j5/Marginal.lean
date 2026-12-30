import WickRotate

/-! Sorted marginal coordinates and the two rotated lower bounds on e. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.Wick

structure Axes (M : Small) (U : Small) (d : T → ℝ) : Prop where
  left : Uᴴ*U = 1
  right : U*Uᴴ = 1
  diag : U*M*Uᴴ = U117.diagR d
  sorted : Antitone d
  nn : ∀ i, 0 ≤ d i

theorem axes_exist {M : Small} (h : M.PosSemidef) : ∃ U d, Axes M U d := by
  let L := h.1
  let V : Small := L.eigenvectorUnitary
  have h1 : Vᴴ*V = 1 := L.eigenvectorUnitary.property.1
  have h2 : V*Vᴴ = 1 := L.eigenvectorUnitary.property.2
  have he : Vᴴ*M*V = U117.diagR L.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using!
      L.conjStarAlgAut_star_eigenvectorUnitary
  let σ := Tuple.sort (fun i => -L.eigenvalues i)
  let R := V.submatrix id σ
  have hh : Rᴴ * R = 1 := by
    change Vᴴ.submatrix σ id * V.submatrix id σ = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,h1,submatrix_one_equiv]
  have hk : R * Rᴴ = 1 := by
    change V.submatrix id σ * Vᴴ.submatrix σ id = 1
    rw [submatrix_mul_equiv,h2,submatrix_id_id]
  refine ⟨Rᴴ,L.eigenvalues ∘ σ,⟨by rwa [conjTranspose_conjTranspose],
    by rwa [conjTranspose_conjTranspose],?_,?_,fun i => h.eigenvalues_nonneg (σ i)⟩⟩
  · rw [conjTranspose_conjTranspose]
    change Vᴴ.submatrix σ id * M * V.submatrix id σ = _
    have h3 : Vᴴ.submatrix σ id * M = (Vᴴ*M).submatrix σ id :=
      (Matrix.submatrix_mul Vᴴ M σ id id Function.bijective_id).symm
    rw [h3,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,he]
    ext i j
    simp [U117.diagR,diagonal_apply]
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -L.eigenvalues k) hij)

variable {M U : Small} {d : T → ℝ}

theorem Axes.trace (h : Axes M U d) :
    M.trace.re = d 0+d 1+d 2 := by
  have ht := congrArg Matrix.trace h.diag
  rw [trace_mul_cycle,h.left,one_mul,U117.diagR,Matrix.trace_diagonal,Fin.sum_univ_three] at ht
  rw [ht]; simp

theorem Axes.square (h : Axes M U d) :
    (tr2 M).re = Cubic.sq3 (d 0) (d 1) (d 2) := by
  have he : U*(M*M)*Uᴴ = U117.diagR d * U117.diagR d := by
    rw [← h.diag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,h.left,Matrix.one_mul]
  have ht := congrArg Matrix.trace he
  rw [trace_mul_cycle,h.left,one_mul,U117.diagR,diagonal_mul_diagonal,
    Matrix.trace_diagonal,Fin.sum_univ_three] at ht
  rw [tr2,ht]
  simp [Cubic.sq3,sq]

theorem Axes.cube (h : Axes M U d) :
    (tr3 M).re = Cubic.cube3 (d 0) (d 1) (d 2) := by
  have he : U*(M*M*M)*Uᴴ = U117.diagR d * U117.diagR d * U117.diagR d := by
    rw [← h.diag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,h.left,Matrix.one_mul,← Matrix.mul_assoc Uᴴ,h.left,Matrix.one_mul]
  have ht := congrArg Matrix.trace he
  rw [trace_mul_cycle,h.left,one_mul,U117.diagR,diagonal_mul_diagonal,diagonal_mul_diagonal,
    Matrix.trace_diagonal,Fin.sum_univ_three] at ht
  rw [tr3,ht]
  simp [Cubic.cube3,pow_succ]

theorem Axes.cap (h : Axes M U d) {Z : Small} (hp : Z.PosSemidef) :
    (M*Z).trace.re ≤ Z.trace.re*d 0 := by
  let Y := U*Z*Uᴴ
  have hy : Y.PosSemidef := hp.mul_mul_conjTranspose_same U
  have he : (M*Z).trace = (U117.diagR d * Y).trace := by
    rw [← h.diag]
    unfold Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,h.left,Matrix.one_mul, ← Matrix.mul_assoc M,
      ← Matrix.mul_assoc U,trace_mul_cycle,h.left,Matrix.one_mul]
  have ht : Z.trace = Y.trace := by unfold Y; rw [trace_mul_cycle,h.left,Matrix.one_mul]
  rw [he,ht,Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [diag_apply,diag_apply,U117.diagR,diagonal_mul,Complex.re_ofReal_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.sorted (Fin.zero_le i)) (Complex.nonneg_iff.mp
    (hy.diag_nonneg : 0 ≤ Y i i)).1

#print axioms axes_exist
#print axioms Axes.cap
end Qutrit.Wick

namespace Qutrit.Wick
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
open Qutrit.Cubic

theorem marginal_lower {W : Big} (hw : BlockPositive W) (ht : W.trace=1)
    {U V : Small} {d f : T → ℝ}
    (hd : Axes (marginalA W) U d) (hf : Axes (marginalB W) V f) :
    lower (d 0) (d 1) (d 2) (f 0) (f 1) (f 2) (1-(tr2 W).re) ≤ (both W).re := by
  let R := rotate U W
  have hp : BlockPositive R := rotate_pos hw _
  have hr : R.trace = 1 := (rotate_trace hd.left W).trans ht
  have ha : marginalA R = U117.diagR d := (margA_rotate U W).trans hd.diag
  have hb : marginalB R = marginalB W := margB_rotate hd.left W
  have hc : tr2 R = tr2 W := by
    unfold tr2 R
    rw [rotate_product hd.left,rotate_trace hd.left]
  have h0 := row0_lower hp hr ha
  rw [hc,hb,hf.square] at h0
  have h2 : rowMoment R 2 ≤ d 2*f 0 := by
    rw [rowMoment,hb,← trace_diagonal ha 2]
    exact hf.cap (diagonal_pair hp 2)
  have hs := moment_sum R
  rw [hb,hf.square] at hs
  rw [← both_rotate hd.left W,weight_formula ha]
  change _ ≤ d 0*rowMoment R 0 + d 1*rowMoment R 1 + d 2*rowMoment R 2
  have hL := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr
    (hd.sorted (show (0 : T) ≤ 1 by decide)))
  have hR := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr
    (hd.sorted (show (1 : T) ≤ 2 by decide)))
  unfold lower sq3
  unfold sq3 at hL hs
  linarith only [hL,hR,congrArg (fun t => d 1*t) hs]

theorem joint_marginal {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    7/64-3*(1-(tr2 W).re)^2/4 ≤
      3*(both W).re - (tr3 (marginalA W)).re - (tr3 (marginalB W)).re := by
  obtain ⟨U,d,hd⟩ := axes_exist (marginalA_pos hw)
  obtain ⟨V,f,hf⟩ := axes_exist (marginalB_pos hw)
  have h1 := marginal_lower hw ht hd hf
  have h2 := marginal_lower (switch_block hw) ((switch_tr W).trans ht)
    (U:=V) (V:=U) (d:=f) (f:=d) (by rwa [switch_a]) (by rwa [switch_b])
  have hs : tr2 (switch W) = tr2 W := by rw [tr2,switch_mul,switch_tr]; rfl
  rw [both_swap,hs] at h2
  have hd1 := hd.trace
  have hf1 := hf.trace
  rw [marginalA_trace,ht,Complex.one_re] at hd1
  rw [marginalB_trace,ht,Complex.one_re] at hf1
  rw [hd.cube,hf.cube]
  exact marginal_final (hd.sorted (by decide)) (hd.sorted (by decide)) (hd.nn _)
    (hf.sorted (by decide)) (hf.sorted (by decide)) (hf.nn _) hd1.symm hf1.symm h1 h2

/-- Li–Wang W333, Supplement §S9.2, trace one. -/
theorem W333 {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    3*(tr2 W).re - 73/64 - 3*((tr2 W).re)^2/4 ≤
      (tr3 W).re + (tr3 (revA W)).re := by
  linarith only [joint_marginal hw ht,cubic_contraction hw ht]

#check W333
#print axioms marginal_lower
#print axioms joint_marginal
#print axioms W333
end Qutrit.Wick
