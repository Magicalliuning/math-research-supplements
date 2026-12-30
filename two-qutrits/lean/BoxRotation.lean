import BoxPeaks
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem ppt_score {k : ℕ} {R : Op} (h : PPT (target k R)) {a : Shape} (ha : ShapeOK a) :
    (purePT a * R).trace.re ≤ price k := by
  have h0 : 0≤(purePT a * target k R).trace.re := by
    rw [purePT,pt_bilinear,trace_mul_comm,trace_form]
    exact (Complex.nonneg_iff.mp (h.2.dotProduct_mulVec_nonneg _)).1
  rw [target,Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,mul_one,tr_real_scale,
    purePT,trace_pt,unit_trace (diagv_norm ha),Complex.one_re,mul_one] at h0
  exact sub_nonneg.mp h0

theorem non_pure {k : ℕ} {W Q R : Op} {a : Shape} {L : ℝ}
    (ha : ShapeOK a) (hp : Angular k W Q a L) (hpt : PPT (target k R))
    (ht : price k < (W*R).trace.re) : L<1 := by
  by_contra! hl
  have he := pure_forced (normal_pt ⟨hp.block,hp.trace⟩) (diagv_norm ha) hp.eigen hl
  have hw : W = purePT a := by rw [purePT,← he,pt_involutive]
  rw [hw] at ht
  exact (ppt_score hpt ha).not_gt ht

/-- Rotate a commuting peak projection and the original effect together
    with the witness. Only the latter has a PPT constraint. -/
theorem rotate_pair {k : ℕ} {W Q E U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hw : Normal W) (hq : Proj k Q) (hc : W*Q=Q*W) (hr : Effect k E)
    (hpt : PPT (target k E)) (hs : Sorted (rowPT W) U e s)
    (hu0 : price k < (W*E).trace.re) (hp : price k < (W*Q).trace.re) :
    ∃ A B Z : Op, ∃ a : Shape, ShapeOK a ∧ Angular k A B a (s (e 0)) ∧
      Effect k Z ∧ PPT (target k Z) ∧ price k < (A*Z).trace.re ∧ purity A = purity W := by
  let v := colV U (e 0)
  have hv : star v ⬝ᵥ v=1 := unit_col hs.un _
  have hev : rowPT W *ᵥ v = (s (e 0):ℂ) • v := by rw [hs.out]; exact model_eigen hs.un _ _
  obtain ⟨C,D,a,hu,hd,hn,ho,ht,he⟩ := full_schmidt v
  rw [hv,Complex.one_re] at ht
  let R := carrier C D
  let V := C ⊗ₖ D
  have hR : ortho R := carrier_ortho hu hd
  have hV : ortho V := kron_ortho hu hd
  let A := Rᴴ*W*R
  let Z := Rᴴ*E*R
  let B := Rᴴ*Q*R
  have na : Normal A := normal_action hw (conj_ortho hu) hd
  have qb : Proj k B := proj_action hq hR
  have hab : (A*B).trace.re = (W*Q).trace.re := by
    unfold A B
    rw [movepair hR,ortho_trace hR]
  have eq : rowPT A = Vᴴ*rowPT W*V := pt_pull C D W
  have htZ : (A*Z).trace.re = (W*E).trace.re := by
    unfold A Z
    rw [movepair hR,ortho_trace hR]
  refine ⟨A,B,Z,a,⟨hn,ho,ht.symm⟩,⟨⟨na.1.1,na.2,qb,hp.trans_eq hab.symm⟩,na.1,?_,?_,?_⟩,
    hr.pull hR,?_,hu0.trans_eq htZ.symm,?_⟩
  · unfold A B
    rw [movepair hR,movepair hR,hc]
  · rw [eq]
    exact spectrum_local (normal_pt hw) hs hV
  · change v = V *ᵥ diagv a at he
    rw [eq,← mulVec_mulVec,← mulVec_mulVec,← he,hev,Matrix.mulVec_smul,he,
      Matrix.mulVec_mulVec,hV.1,one_mulVec]
  · have h0 : PPT (Rᴴ*target k E*R) := by
      refine ⟨hpt.1.conjTranspose_mul_mul_same R,?_⟩
      unfold R
      rw [pt_pull]
      exact hpt.2.conjTranspose_mul_mul_same V
    rw [target,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hR.1] at h0
    exact h0
  · unfold A
    rw [purity,movepair hR,ortho_trace hR]
    rfl

end
end Wave.Interval
#print axioms Wave.Interval.ppt_score
#print axioms Wave.Interval.non_pure
#print axioms Wave.Interval.rotate_pair

