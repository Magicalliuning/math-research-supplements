import Rays
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

theorem standardize {k : ℕ} {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : MaxPair k W Q) (hc : W*Q=Q*W)
    (hs : Sorted (rowPT W) U e s) (hp : price k < (W*Q).trace.re) :
    ∃ A B : Op, ∃ a : Shape, ShapeOK a ∧ Angular k A B a (s (e 0)) ∧
      (A*B).trace.re = (W*Q).trace.re ∧ purity A = purity W := by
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
  let B := Rᴴ*Q*R
  have na : Normal A := normal_action hm.1 (conj_ortho hu) hd
  have qb : Proj k B := proj_action hm.2.1 hR
  have hab : (A*B).trace.re = (W*Q).trace.re := by
    unfold A B
    rw [movepair hR,ortho_trace hR]
  have eq : rowPT A = Vᴴ*rowPT W*V := pt_pull C D W
  refine ⟨A,B,a,⟨hn,ho,ht.symm⟩,⟨⟨na.1.1,na.2,qb,hp.trans_eq hab.symm⟩,na.1,?_,?_,?_⟩,
    hab,?_⟩
  · unfold A B
    rw [movepair hR,movepair hR,hc]
  · rw [eq]
    exact spectrum_local (normal_pt hm.1) hs hV
  · change v = V *ᵥ diagv a at he
    rw [eq,← mulVec_mulVec,← mulVec_mulVec,← he,hev,Matrix.mulVec_smul,he,
      Matrix.mulVec_mulVec,hV.1,one_mulVec]
  · unfold A
    rw [purity,movepair hR,ortho_trace hR]
    rfl

end
end Wave.Edge

#print axioms Wave.Edge.standardize
