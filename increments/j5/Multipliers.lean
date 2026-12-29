import Feasibility

/-! Extract the four positive semidefinite multipliers from a separating
functional. The signs of N₀,N₁ come from the two lower slack blocks. -/
noncomputable section
open Set Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.U117
variable {I : Type}

def onK (f : Payload I →ₗ[ℝ] ℝ) : Form I where
  toFun A := -f ((A,0),0,0)
  map_add' A B := by
    rw [show ((A+B,0),0,0) = (((A,0),0,0) : Payload I) + ((B,0),0,0) by simp,
      map_add,neg_add]
  map_smul' t A := by
    rw [show ((t • A,0),0,0) = t • (((A,0),0,0) : Payload I) by simp,
      map_smul,smul_neg]; rfl

def onL (f : Payload I →ₗ[ℝ] ℝ) : Form I where
  toFun A := -f ((0,A),0,0)
  map_add' A B := by
    rw [show ((0,A+B),0,0) = (((0,A),0,0) : Payload I) + ((0,B),0,0) by simp,
      map_add,neg_add]
  map_smul' t A := by
    rw [show ((0,t • A),0,0) = t • (((0,A),0,0) : Payload I) by simp,
      map_smul,smul_neg]; rfl

def onR (f : Payload I →ₗ[ℝ] ℝ) : Form (I ⊕ I) where
  toFun A := f (0,A,0)
  map_add' A B := by
    rw [show (0,A+B,0) = ((0,A,0) : Payload I) + (0,B,0) by simp,map_add]
  map_smul' t A := by
    rw [show (0,t • A,0) = t • ((0,A,0) : Payload I) by simp,map_smul]; rfl

def onS (f : Payload I →ₗ[ℝ] ℝ) : Form (I ⊕ I) where
  toFun A := f (0,0,A)
  map_add' A B := by
    rw [show (0,0,A+B) = ((0,0,A) : Payload I) + (0,0,B) by simp,map_add]
  map_smul' t A := by
    rw [show (0,0,t • A) = t • ((0,0,A) : Payload I) by simp,map_smul]; rfl

theorem components (f : Payload I →ₗ[ℝ] ℝ) (K L : SqM I) (R S : Big I) :
    f ((K,L),R,S) = onR f R + onS f S - onK f K - onL f L := by
  have he : (((K,L),R,S) : Payload I) = (0,R,0)+(0,0,S)+((K,0),0,0)+((0,L),0,0) := by simp
  rw [he,map_add,map_add,map_add]
  simp [onR,onS,onK,onL]

theorem positive_parts {f : Payload I →ₗ[ℝ] ℝ}
    (hf : ∀ p ∈ admissible I, 0 ≤ f (system I p)) :
    PosForm (onK f) ∧ PosForm (onL f) ∧ PosForm (onR f) ∧ PosForm (onS f) := by
  have h0 : (0 : SqM I).PosSemidef := PosSemidef.zero
  have h1 : (0 : Big I).PosSemidef := PosSemidef.zero
  refine ⟨?_,?_,?_,?_⟩
  · intro A ha
    have hh := hf ((0,0),(A,0),0,0) ⟨⟨h0,h0⟩,⟨ha,h0⟩,h1,h1⟩
    simpa [system,components f] using hh
  · intro A ha
    have hh := hf ((0,0),(0,A),0,0) ⟨⟨h0,h0⟩,⟨h0,ha⟩,h1,h1⟩
    simpa [system,components f] using hh
  · intro A ha
    have hh := hf ((0,0),(0,0),A,0) ⟨⟨h0,h0⟩,⟨h0,h0⟩,ha,h1⟩
    simpa [system,components f] using hh
  · intro A ha
    have hh := hf ((0,0),(0,0),0,A) ⟨⟨h0,h0⟩,⟨h0,h0⟩,h1,ha⟩
    simpa [system,components f] using hh

variable [Fintype I]

theorem trace_blocks (A B C D : SqM I) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂]

theorem eval_embed (H : Big I) (A B : SqM I) :
    dualEval H (embed A B) = dualEval H.toBlocks₁₁ A + dualEval H.toBlocks₂₂ B := by
  change (H * embed A B).trace.re = _
  conv_lhs => rw [← fromBlocks_toBlocks H]
  rw [embed,fromBlocks_multiply,trace_blocks, Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,
    Complex.add_re]
  rfl

omit [Fintype I] in
theorem blocks_pos {H : Big I} (h : H.PosSemidef) :
    H.toBlocks₁₁.PosSemidef ∧ H.toBlocks₂₂.PosSemidef :=
  ⟨h.submatrix Sum.inl,h.submatrix Sum.inr⟩

theorem eval_residue (A B C M : SqM I) :
    dualEval (A+B-C) M = dualEval A M + dualEval B M - dualEval C M := by
  change ((A+B-C)*M).trace.re = _
  rw [Matrix.sub_mul,Matrix.add_mul,trace_sub,trace_add,Complex.sub_re,Complex.add_re]
  rfl

theorem pair_via_multipliers {K L : SqM I} {R S : Big I}
    (hk : K.IsHermitian) (hl : L.IsHermitian) (hr : R.IsHermitian) (hs : S.IsHermitian)
    (h : ∀ H G : Big I, ∀ N M : SqM I, H.PosSemidef → G.PosSemidef →
      N.PosSemidef → M.PosSemidef →
      (H.toBlocks₁₁+G.toBlocks₁₁-N).PosSemidef →
      (H.toBlocks₂₂+G.toBlocks₂₂-M).PosSemidef →
      0 ≤ dualEval H R + dualEval G S - dualEval N K - dualEval M L) :
    FeasiblePair K L R S := by
  refine pair_via_functionals K L R S ?_
  intro f hf
  obtain ⟨hp0,hp1,hp2,hp3⟩ := positive_parts hf
  obtain ⟨N,hn,hn'⟩ := operator_dual _ hp0
  obtain ⟨M,hm,hm'⟩ := operator_dual _ hp1
  obtain ⟨H,hH,hH'⟩ := operator_dual _ hp2
  obtain ⟨G,hG,hG'⟩ := operator_dual _ hp3
  have ht (A B : SqM I) (ha : A.PosSemidef) (hb : B.PosSemidef) :
      0 ≤ dualEval (H.toBlocks₁₁+G.toBlocks₁₁-N) A +
        dualEval (H.toBlocks₂₂+G.toBlocks₂₂-M) B := by
    have hh := hf ((A,B),(0,0),0,0) ⟨⟨ha,hb⟩,⟨PosSemidef.zero,PosSemidef.zero⟩,
      PosSemidef.zero,PosSemidef.zero⟩
    have he : 0 ≤ f ((A,B),embed A B,embed A B) := by simpa [system] using hh
    rw [components,hn' _ ha.1,hm' _ hb.1,hH' _ (embed_psd ha hb).1,
      hG' _ (embed_psd ha hb).1,eval_embed,eval_embed] at he
    rw [eval_residue,eval_residue]
    linarith
  rw [components,hH' _ hr,hG' _ hs,hn' _ hk,hm' _ hl]
  apply h H G N M hH hG hn hm
  · apply (eval_iff (((blocks_pos hH).1.1.add (blocks_pos hG).1.1).sub hn.1)).mpr
    intro u
    simpa using ht (mark u) 0 (posSemidef_vecMulVec_self_star _) PosSemidef.zero
  · apply (eval_iff (((blocks_pos hH).2.1.add (blocks_pos hG).2.1).sub hm.1)).mpr
    intro u
    simpa using ht 0 (mark u) PosSemidef.zero (posSemidef_vecMulVec_self_star _)

#print axioms pair_via_multipliers
end Qutrit.U117
