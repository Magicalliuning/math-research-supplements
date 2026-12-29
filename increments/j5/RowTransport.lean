import DeficitBlocks

/-! Natural change of coordinates for a physical row operation and for
its partial transpose. The two actions differ by complex conjugation. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate Real
namespace Qutrit.U711
open U117

abbrev Axis := Matrix (Fin 2) (Fin 2) ℂ
def mirror (U : Axis) : Axis := (Uᴴ)ᵀ

theorem mirror_twice (U : Axis) : mirror (mirror U) = U := by
  ext i j
  simp [mirror]

theorem transpose_iso {U : Axis} (h : IsFrame U) : IsFrame Uᵀ := by
  have he : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; rfl
  rw [IsFrame,he,← transpose_mul,← transpose_mul,h.2,h.1,transpose_one]
  exact ⟨rfl,rfl⟩

theorem inverse_iso {I : Type} [Fintype I] [DecidableEq I]
    {U : SqM I} (h : IsFrame U) : IsFrame Uᴴ := by
  rw [IsFrame,conjTranspose_conjTranspose]
  exact ⟨h.2,h.1⟩

theorem mirror_iso {U : Axis} (h : IsFrame U) : IsFrame (mirror U) :=
  transpose_iso (inverse_iso h)

theorem extended_iso {U : Axis} (h : IsFrame U) : IsFrame (Zeta2.extendPair U) := by
  have ht := Zeta2.extend_iso h.1
  exact ⟨ht,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp ht⟩

theorem pair_move {I : Type} [Fintype I] [DecidableEq I] {U : SqM I} (h : IsFrame U)
    {x y : I × Fin 3 → ℂ} (hx : Pair x y) :
    Pair (Zeta2.move U x) (Zeta2.move U y) :=
  ⟨(Zeta2.move_dot h.1 ..).trans hx.first,(Zeta2.move_dot h.1 ..).trans hx.second,
    (Zeta2.move_dot h.1 ..).trans hx.orth⟩

theorem row_sub {I : Type} [Fintype I] (U : SqM I) (M N : SqM (I × Fin 3)) :
    Zeta2.rowMap U (M-N) = Zeta2.rowMap U M - Zeta2.rowMap U N := by
  unfold Zeta2.rowMap
  rw [Matrix.mul_sub,Matrix.sub_mul]

theorem row_mark {I : Type} [Fintype I] (U : SqM I) (x y : I × Fin 3 → ℂ) (A B : ℝ) :
    Zeta2.rowMap U (mark2 A B x y) = mark2 A B (Zeta2.move U x) (Zeta2.move U y) := by
  rw [mark2,mark2,Zeta2.rowMap_add,Zeta2.rowMap_scale,Zeta2.rowMap_scale,
    show Zeta2.rowMap U (mark x) = mark (Zeta2.move U x) from Zeta2.rowMap_ket ..,
    show Zeta2.rowMap U (mark y) = mark (Zeta2.move U y) from Zeta2.rowMap_ket ..]

theorem row_sep {T : Op} (U : RowOp) (h : Sep T) : Sep (Zeta2.rowMap U T) := by
  induction h with
  | zero => simpa [Zeta2.rowMap] using Sep.zero
  | product a b =>
    rw [← pair_outer,Zeta2.rowMap_product]
    exact kron_sep ((Zeta2.ket_pos _).mul_mul_conjTranspose_same U) (Zeta2.ket_pos _)
  | add _ _ ha hb => rw [Zeta2.rowMap_add]; exact .add ha hb
  | scale hr _ ha => rw [Zeta2.rowMap_scale]; exact .scale hr ha

theorem row_compose (U V : Axis) (T : Two) :
    Zeta2.rowMap U (Zeta2.rowMap V T) = Zeta2.rowMap (U*V) T := by
  unfold Zeta2.rowMap
  let F := U ⊗ₖ (1 : RowOp)
  let G := V ⊗ₖ (1 : RowOp)
  have he : F*G = (U*V) ⊗ₖ (1 : RowOp) := by
    unfold F G; rw [← mul_kronecker_mul,one_mul]
  rw [← he]
  simp only [F,G,conjTranspose_mul,Matrix.mul_assoc]

theorem row_inverse {U : Axis} (h : IsFrame U) (T : Two) :
    Zeta2.rowMap Uᴴ (Zeta2.rowMap U T) = T := by
  rw [row_compose,h.1,Zeta2.rowMap,one_kronecker_one,one_mul,conjTranspose_one,mul_one]

theorem eval_move {U : Axis} (h : IsFrame U) (M : Two) (z : PlaneVec) :
    energy (Zeta2.rowMap U M) (Zeta2.move U z) = energy M z := by
  let F := U ⊗ₖ (1 : RowOp)
  have he : Fᴴ * F = 1 := by
    unfold F
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h.1,one_mul,
      one_kronecker_one]
  change energy (F*M*Fᴴ) (F *ᵥ z) = _
  rw [energy,mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,he,mul_one,← mulVec_mulVec,
    star_mulVec,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec]
  rfl

theorem map_include (U : Axis) (M : Two) :
    Zeta2.rowMap (Zeta2.extendPair U) (includeTwo M) = includeTwo (Zeta2.rowMap U M) := by
  let L := Zeta2.edgeMap 0 1
  have he : Zeta2.extendPair U * L = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,L,Zeta2.extendPair,
        Zeta2.edgeMap,Zeta2.keepRow,Zeta2.third_ne]
  have ht : (Zeta2.extendPair U ⊗ₖ (1 : RowOp))*(L ⊗ₖ (1 : RowOp)) =
      (L ⊗ₖ (1 : RowOp))*(U ⊗ₖ (1 : RowOp)) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,he]
  change Zeta2.rowMap _ (Zeta2.rowMap L M) = Zeta2.rowMap L (Zeta2.rowMap U M)
  unfold Zeta2.rowMap
  have hr {I J K : Type} [Fintype J] [Fintype K] (X : Matrix I J ℂ)
      (Y : Matrix J K ℂ) (Z : SqM K) : X*(Y*Z*Yᴴ)*Xᴴ = (X*Y)*Z*(X*Y)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [hr,hr,ht]

#print axioms eval_move
#print axioms map_include
end Qutrit.U711
