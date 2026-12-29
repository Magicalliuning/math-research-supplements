import WickEnergy
import FullArc

/-! An operator-free proof of the off-diagonal Frobenius bound. Use
a two-row PPT test with the actual negative off-diagonal block. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.Wick

theorem eval_prod {W : Big} (h : BlockPositive W) : PositiveOnProducts (pairing W) := by
  intro a b
  change (W * vecMulVec (ket a b) (star (ket a b))).trace.re ≥ 0
  rw [mul_vecMulVec, trace_vecMulVec,dotProduct_comm]
  exact h.2 a b

theorem block_sum (W M : Big) :
    pairing W M = ∑ i, ∑ j, (sub W i j * sub M j i).trace.re := by
  change (W*M).trace.re = _
  rw [trace_two]
  simp only [Complex.re_sum]

def sparseTest (i j : T) (A X B : Small) :=
  Zeta2.edge i j (Zeta2.pairBlocks A X Xᴴ B)

theorem sparse_eval {W : Big} (h : W.IsHermitian) (i j : T) (A X B : Small) :
    pairing W (sparseTest i j A X B) =
    (sub W i i*A).trace.re + (sub W j j*B).trace.re + 2*(sub W i j*Xᴴ).trace.re := by
  have hh (k l : T) : sub (sparseTest i j A X B) k l =
      (if l = i then (if k = i then A else 0) + (if k = j then Xᴴ else 0) else 0) +
      (if l = j then (if k = i then X else 0) + (if k = j then B else 0) else 0) := by
    change Zeta2.sect _ _ _ = _
    rw [sparseTest,Zeta2.sect_edge]
    rfl
  have he : (sub W j i * X).trace.re = (sub W i j * Xᴴ).trace.re := by
    rw [← sub_adj h, U117.real_flip]
  rw [block_sum]
  have iteE (p : Prop) [Decidable p] (M N : Small) :
      (M*(if p then N else 0)).trace.re = if p then (M*N).trace.re else 0 := by
    split <;> simp
  have addE (M N L : Small) : (M*(N+L)).trace.re = (M*N).trace.re + (M*L).trace.re := by
    rw [Matrix.mul_add,trace_add,Complex.add_re]
  simp only [hh,addE,iteE,Finset.sum_add_distrib, Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [he]
  ring
theorem row_product {W : Big} (h : BlockPositive W) (i j : T) :
    hs (sub W i j) ≤ (sub W i i).trace.re * (sub W j j).trace.re := by
  let A := sub W i i
  let B := sub W j j
  let X := sub W i j
  have hA : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp (diagonal_pair h i).trace_nonneg).1
  have hB : 0 ≤ B.trace.re := (Complex.nonneg_iff.mp (diagonal_pair h j).trace_nonneg).1
  have test (s t : ℝ) (hs' : 0 ≤ s) (ht : 0 ≤ t) (hst : ‖X‖^2 ≤ s*t) :
      2*‖X‖^2 ≤ s*A.trace.re + t*B.trace.re := by
    have pos (s : ℝ) (z : C) : s*U117.sqLen z ≤ U117.energy (s • (1 : Small)) z := by
      rw [U117.energy_scale,U117.energy,one_mulVec,U117.sqLen_dot,Complex.ofReal_re]
    have hp : U117.LocalPPT (s • (1 : Small)) (-X) (t • (1 : Small)) := by
      have hh (c : ℝ) : (c • (1 : Small)).IsHermitian := isHermitian_one.smul (by rfl)
      constructor
      · exact U117.strong_psd (hh s) (hh t) hs' ht (by simpa using hst) (pos s) (pos t)
      · have h0 := U117.strong_psd (X:=(-X)ᴴ) (hh s) (hh t) hs' ht
          (by simpa using hst) (pos s) (pos t)
        rwa [conjTranspose_conjTranspose] at h0
    have hc := (sep_of_old (U117.edge_sep hp i j)).evaluate (eval_prod h)
    change 0 ≤ pairing W (sparseTest i j _ _ _) at hc
    rw [sparse_eval h.1,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,
      conjTranspose_neg,Matrix.mul_neg,trace_neg,Complex.neg_re,trace_smul,trace_smul,
      Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hc
    have he : (sub W i j*Xᴴ).trace.re = ‖X‖^2 := by
      change (X*Xᴴ).trace.re = _
      rw [U117.gram_trace,Complex.ofReal_re]
    rw [he] at hc
    unfold A B
    linarith
  by_contra! he
  change A.trace.re * B.trace.re < ‖X‖^2 at he
  obtain ⟨s,hs0,hs1⟩ : ∃ s : ℝ, 0 < s ∧ s*A.trace.re < ‖X‖^2 ∧ B.trace.re ≤ s := by
    by_cases hz : A.trace.re = 0
    · exact ⟨B.trace.re+1,by linarith,by rw [hz]; rw [hz] at he; linarith,by linarith⟩
    have hg : 0 < A.trace.re := hA.lt_of_ne (Ne.symm hz)
    have hh : B.trace.re < ‖X‖^2/A.trace.re := (lt_div_iff₀ hg).mpr (by linarith)
    obtain ⟨s,hs0,hs1⟩ := exists_between hh
    exact ⟨s,hB.trans_lt hs0,(lt_div_iff₀ hg).mp hs1,hs0.le⟩
  have ht : 0 ≤ ‖X‖^2 / s := by positivity
  have hh := test s _ hs0.le ht (mul_div_cancel₀ _ hs0.ne').ge
  have hl := mul_le_mul_of_nonneg_left hs1.2 ht
  rw [div_mul_cancel₀ _ hs0.ne'] at hl
  linarith [hs1.1]

#print axioms row_product
end Qutrit.Wick
