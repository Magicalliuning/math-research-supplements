import Control

/-! Positive real linear functionals on complex matrices represented on
the Hermitian subspace. Dimension-independent version for the two-row
cone argument. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U117
variable {I : Type} [Fintype I]

abbrev Form (I : Type) := SqM I →ₗ[ℝ] ℝ
def dualEval (A : SqM I) : Form I where
  toFun B := (A*B).trace.re
  map_add' B C := by rw [Matrix.mul_add,trace_add,Complex.add_re]
  map_smul' r B := by rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

def PosForm (f : Form I) : Prop := ∀ A, A.PosSemidef → 0 ≤ f A

theorem eval_mark (A : SqM I) (u : I → ℂ) :
    dualEval A (mark u) = energy A u := by
  change (A * mark u).trace.re = _
  rw [trace_mul_comm,trace_mark]
  rfl

theorem eval_iff {A : SqM I} (ha : A.IsHermitian) :
    A.PosSemidef ↔ ∀ u, 0 ≤ dualEval A (mark u) := by
  simp only [eval_mark]
  exact ⟨fun h => energy_nonneg h, psd_of_energy ha⟩

def matrixOf [DecidableEq I] (f : Form I) : SqM I := Matrix.of fun i j =>
  (f (Matrix.single j i 1) : ℂ) - (f (Matrix.single j i Complex.I) : ℂ)*Complex.I

theorem matrixOf_entry [DecidableEq I] (f : Form I) (i j : I) (z : ℂ) :
    dualEval (matrixOf f) (Matrix.single i j z) = f (Matrix.single i j z) := by
  change (Matrix.trace (matrixOf f * Matrix.single i j z)).re = _
  rw [Matrix.trace_mul_single]
  have he : Matrix.single i j z = z.re • (Matrix.single i j 1 : SqM I) +
      z.im • (Matrix.single i j Complex.I : SqM I) := by
    rw [smul_single, smul_single, ← single_add, Complex.real_smul, Complex.real_smul,
      mul_one, Complex.re_add_im]
  conv_rhs => rw [he,map_add,map_smul,map_smul]
  simp [matrixOf]
  ring

theorem operator_dual (f : Form I) (hf : PosForm f) :
    ∃ A : SqM I, A.PosSemidef ∧ ∀ B : SqM I, B.IsHermitian → f B = dualEval A B := by
  classical
  let M := matrixOf f
  let A := (2 : ℝ)⁻¹ • (M + Mᴴ)
  have ha : A.IsHermitian := by
    apply IsHermitian.smul _ (by rfl)
    unfold IsHermitian
    rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hrep (B : SqM I) (hb : B.IsHermitian) : f B = dualEval A B := by
    have h1 : f B = dualEval M B := by
      rw [matrix_eq_sum_single B]
      simp only [M,map_sum,matrixOf_entry]
    have he : (Mᴴ * B).trace.re = (M * B).trace.re := by
      rw [trace_mul_comm,← hb.eq,← conjTranspose_mul,trace_conjTranspose,hb.eq]
      rfl
    rw [h1]
    change (M*B).trace.re = (A*B).trace.re
    unfold A
    rw [Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.add_re,he]
    ring
  refine ⟨A,(eval_iff ha).mpr ?_,hrep⟩
  intro u
  have hm : (mark u).PosSemidef := posSemidef_vecMulVec_self_star _
  rw [← hrep _ hm.1]
  exact hf _ hm

theorem closed_psd : IsClosed {A : SqM I | A.PosSemidef} := by
  have he : {A : SqM I | A.PosSemidef} =
      {A : SqM I | Aᴴ = A} ∩ {A : SqM I | ∀ z, 0 ≤ energy A z} := by
    ext A
    exact ⟨fun h => ⟨h.1,energy_nonneg h⟩,fun h => psd_of_energy h.1 h.2⟩
  rw [he,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    simp only [energy, mulVec, dotProduct]
    fun_prop

omit [Fintype I] in
theorem convex_psd : Convex ℝ {A : SqM I | A.PosSemidef} :=
  fun _ ha _ hb _ _ hs ht _ => (ha.smul hs).add (hb.smul ht)

#print axioms operator_dual
#print axioms closed_psd
end Qutrit.U117
