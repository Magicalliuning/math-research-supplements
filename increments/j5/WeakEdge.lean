import FiberBound

/-! Two-row separability for each strong-to-weak cross block.
The off-diagonal block is kept unchanged. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U711
open U117 U126

abbrev RowOp := Matrix (Fin 3) (Fin 3) ℂ

def cross (x y u v : LocalVec) (A B : ℝ) := A • dy x u + B • dy y v

theorem cross_gram {u v : LocalVec} (h : Pair u v) (x y : LocalVec) (A B : ℝ) :
    cross x y u v A B * (cross x y u v A B)ᴴ = mark2 (A^2) (B^2) x y := by
  simp only [cross,conjTranspose_add,conjTranspose_smul,star_trivial,dy_adj]
  simp [dy,mark2,mark,Matrix.mul_add,Matrix.add_mul,
    vecMulVec_mul_vecMulVec,h.first,h.second,h.orth,h.reverse,smul_smul,sq]

theorem cross_price {x y u v : LocalVec} {A B r : ℝ} (h : Pair u v)
    (hr : RowBound x y A B r) (z t : LocalVec) :
    ‖evalC (cross x y u v A B) z t‖^2 ≤ r*sqLen z*sqLen t := by
  let X := cross x y u v A B
  have he : sqLen (Xᴴ *ᵥ z) ≤ r*sqLen z := by
    unfold X; rw [← energy_of_gram,cross_gram h,mark2_energy]
    exact hr.2 _
  rw [evalC,adjoint_inner]
  exact (dot_sq_le _ _).trans (mul_le_mul_of_nonneg_right he (sqLen_nn _))

theorem small_identity (k : ℝ) (z : LocalVec) :
    energy (k • (1 : RowOp)) z = k * sqLen z := by
  rw [energy_scale,energy,one_mulVec,sqLen_dot,Complex.ofReal_re]

def crossScaled (x y u v : LocalVec) (a A B : ℝ) :=
  (-(√(1-a)*√a)) • cross x y u v A B

theorem scaled_bound {x y u v : LocalVec} {a A B r k d : ℝ}
    (h : Pair u v) (ha : 0 ≤ a) (ht : a ≤ 1) (hr : RowBound x y A B r)
    (he : a*(1-a)*r ≤ d*k) (z t : LocalVec) :
    ‖evalC (crossScaled x y u v a A B) z t‖^2 ≤
      energy (k • (1 : RowOp)) z * energy (d • (1 : RowOp)) t := by
  rw [crossScaled,eval_smul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    neg_sq,mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht),Real.sq_sqrt ha,
    small_identity,small_identity]
  linarith only [mul_le_mul_of_nonneg_left (cross_price h hr z t)
    (mul_nonneg (sub_nonneg.mpr ht) ha),
    mul_le_mul_of_nonneg_right he (mul_nonneg (sqLen_nn z) (sqLen_nn t))]

theorem edge_ppt {x y u v : LocalVec} {a A B r k d : ℝ}
    (h : Pair u v) (ha : 0 ≤ a) (ht : a ≤ 1) (hr : RowBound x y A B r)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (he : a*(1-a)*r ≤ d*k) :
    LocalPPT (k • (1 : RowOp)) (crossScaled x y u v a A B) (d • (1 : RowOp)) := by
  have hp : (k • (1 : RowOp)).PosSemidef := PosSemidef.one.smul hk
  have hq : (d • (1 : RowOp)).PosSemidef := PosSemidef.one.smul hd
  have hh := scaled_bound h ha ht hr he
  refine ⟨edge_pos hp hq hh,?_⟩
  let X := crossScaled x y u v a A B
  have hb (z t : LocalVec) : ‖evalC Xᴴ z t‖^2 ≤
      energy (k • (1 : RowOp)) z * energy (d • (1 : RowOp)) t := by
    have he' : evalC Xᴴ z t = star (evalC X t z) := by
      rw [evalC,evalC,adjoint_inner,conjTranspose_conjTranspose,Matrix.star_dotProduct]
    rw [he',norm_star,small_identity,small_identity]
    have hl := hh t z
    rw [small_identity,small_identity] at hl
    linarith only [show ‖evalC X t z‖^2 ≤ k*sqLen t*(d*sqLen z) from hl]
  have hs := edge_pos hp hq hb
  rwa [conjTranspose_conjTranspose] at hs

#print axioms edge_ppt
end Qutrit.U711
