import Unscaled
import Multipliers

/-! Joint ordinary/transposed feasibility in Li–Wang U117 (5)–(8).
No SDP solver, duality assumption or approximate feasibility is used. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U117
variable {I : Type} [Fintype I]

def row0 (B : Big I) : Matrix I (I ⊕ I) ℂ := B.submatrix Sum.inl id
def row1 (B : Big I) : Matrix I (I ⊕ I) ℂ := B.submatrix Sum.inr id

theorem factor_big {H : Big I} (h : H.PosSemidef) :
    ∃ P Q : Matrix I (I ⊕ I) ℂ, H = fromBlocks (P*Pᴴ) (P*Qᴴ) (Q*Pᴴ) (Q*Qᴴ) := by
  classical
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let A := Bᴴ
  have he : H = A * Aᴴ := by rw [hb,star_eq_conjTranspose]; simp [A]
  refine ⟨row0 A,row1 A,?_⟩
  rw [he]
  ext i j
  cases i <;> cases j <;> rfl

def side [DecidableEq I] (F : Twin I) := (1 : SqM I) + mark (F.col 0)
def costOp (F : Twin I) (r : ℝ) (z : I → ℂ) :=
  (r*a F) • mark z - mark (F.col 1)

theorem side_herm [DecidableEq I] (F : Twin I) : (side F).IsHermitian :=
  isHermitian_one.add (posSemidef_vecMulVec_self_star _).1

theorem cost_herm (F : Twin I) (r : ℝ) (z : I → ℂ) : (costOp F r z).IsHermitian :=
  ((posSemidef_vecMulVec_self_star z).1.smul (by rfl)).sub (posSemidef_vecMulVec_self_star _).1

theorem raw_fee_eval [DecidableEq I] (F : Twin I) (r : ℝ) (T N : SqM I) (z : I → ℂ) :
    rawFee F r T N z = dualEval T (side F) - dualEval N (costOp F r z) := by
  rw [side,costOp,map_sub,map_add,map_smul,eval_mark,eval_mark,eval_mark,smul_eq_mul]
  have ht : dualEval T 1 = T.trace.re := by change (T*1).trace.re = _; rw [Matrix.mul_one]
  rw [ht,rawFee]
  ring

theorem real_flip (A B : SqM I) : (Aᴴ*B).trace.re = (A*Bᴴ).trace.re := by
  rw [trace_mul_comm,show B*Aᴴ = (A*Bᴴ)ᴴ by simp,trace_conjTranspose]
  rfl

theorem block_eval (T U Y A B X : SqM I) :
    dualEval (fromBlocks T Y Yᴴ U) (fromBlocks A X Xᴴ B) =
    dualEval T A + dualEval U B + 2*(X*Yᴴ).trace.re := by
  change ((fromBlocks T Y Yᴴ U)*(fromBlocks A X Xᴴ B)).trace.re = _
  rw [fromBlocks_multiply, trace_blocks, trace_add,trace_add,Complex.add_re,Complex.add_re,
    Complex.add_re,trace_mul_comm Y Xᴴ, real_flip X Y,trace_mul_comm Yᴴ X]
  change _ = (T*A).trace.re + (U*B).trace.re + _
  ring

theorem eval_add_left (T U A : SqM I) :
    dualEval (T+U) A = dualEval T A + dualEval U A := by
  change ((T+U)*A).trace.re = _
  rw [Matrix.add_mul,trace_add,Complex.add_re]
  rfl

theorem coupled_eval (T U Y R S Z A B X : SqM I) :
    dualEval (fromBlocks T Y Yᴴ U) (fromBlocks A X Xᴴ B) +
      dualEval (fromBlocks R Z Zᴴ S) (fromBlocks A Xᴴ X B) =
    dualEval (T+R) A + dualEval (U+S) B + 2*(X*(Y+Zᴴ)ᴴ).trace.re := by
  have he : dualEval (fromBlocks R Z Zᴴ S) (fromBlocks A Xᴴ X B) =
      dualEval R A + dualEval S B + 2*(X*Z).trace.re := by
    simpa only [conjTranspose_conjTranspose,real_flip X Zᴴ] using block_eval R S Z A B Xᴴ
  rw [he,block_eval,eval_add_left,eval_add_left,conjTranspose_add,conjTranspose_conjTranspose,
    Matrix.mul_add,trace_add,Complex.add_re]
  ring

theorem paired_factors (P Q R S : Matrix I (I ⊕ I) ℂ)
    (F G : Twin I) [DecidableEq I] (r : ℝ) (z : I → ℂ) (N M : SqM I) :
    let X := F*Gᴴ
    let A := fromBlocks (P*Pᴴ) (P*Qᴴ) (Q*Pᴴ) (Q*Qᴴ)
    let B := fromBlocks (R*Rᴴ) (R*Sᴴ) (S*Rᴴ) (S*Sᴴ)
    dualEval A (fromBlocks (side F) X Xᴴ (side G)) +
      dualEval B (fromBlocks (side F) Xᴴ X (side G)) -
      dualEval N (costOp F r z) - dualEval M (costOp G r z) =
    rawFee F r (gramSum P R) N z + rawFee G r (gramSum Q S) M z +
      2*(X*(P*Qᴴ+S*Rᴴ)ᴴ).trace.re := by
  intro X A B
  have hh := coupled_eval (P*Pᴴ) (Q*Qᴴ) (P*Qᴴ) (R*Rᴴ) (S*Sᴴ) (R*Sᴴ) (side F) (side G) X
  simp only [conjTranspose_mul,conjTranspose_conjTranspose] at hh
  unfold A B
  rw [hh,raw_fee_eval,raw_fee_eval,gramSum,gramSum]
  ring

theorem primal_pair [DecidableEq I] (F G : Twin I) {r : ℝ} (hr : 0 < r)
    (ha : 0 < a G) (hab : a G ≤ a F) (hh : ‖perturbGram F G r‖^2 ≤ 4)
    {z : I → ℂ} (hz : sqLen z = 1) :
    FeasiblePair (costOp F r z) (costOp G r z)
      (fromBlocks (side F) (F*Gᴴ) (F*Gᴴ)ᴴ (side G))
      (fromBlocks (side F) (F*Gᴴ)ᴴ (F*Gᴴ) (side G)) := by
  apply pair_via_multipliers (cost_herm ..) (cost_herm ..)
    (IsHermitian.fromBlocks (side_herm F) (by simp) (side_herm G))
    (IsHermitian.fromBlocks (side_herm F) (by simp) (side_herm G))
  intro A B N M hA hB hn hm h0 h1
  obtain ⟨P,Q,rfl⟩ := factor_big hA
  obtain ⟨R,S,rfl⟩ := factor_big hB
  exact (paired_factors P Q R S F G r z N M).symm ▸
    dual_unscaled F G hr ha hab hh P Q R S hn hm h0 h1 hz

#print axioms primal_pair
end Qutrit.U117
