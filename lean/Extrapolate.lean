import PureEdge
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

theorem pure_prod_zero {a : Shape} {x y : Col}
    (h : star y ⬝ᵥ (fun i => (a i:ℂ)*x i) = 0) :
    (star (tensorCol x y) ⬝ᵥ purePT a *ᵥ tensorCol x y).re = 0 := by
  have e : star (diagv a) ⬝ᵥ tensorCol (star x) y =
      star (star y ⬝ᵥ (fun i => (a i:ℂ)*x i)) := by
    simp [dotProduct,diagv,tensorCol,Fintype.sum_prod_type,star_sum,apply_ite star]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← trace_form,purePT,pt_bilinear,tensor_ket_pt,ket_trace,e,h,star_zero,norm_zero]
  norm_num

theorem pt_delta (W H : Op) (r : ℝ) :
    rowPT (H+r • (W-H)) = rowPT H + r • (rowPT W-rowPT H) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  rfl
theorem extrapolate {k : ℕ} {W Q : Op} {a : Shape} {L t : ℝ}
    (ha : ShapeOK a) (hp : Angular k W Q a L) (h : PureUpper k t)
    (ht : 1+t⁻¹ < (W*Q).trace.re) (hl : threshold k ≤ L) :
    ∃ X, EdgeTest k X Q a := by
  have hm := critical_lt ha hp h ht
  let r := (1-threshold k)/(1-L)
  have hr : 1 ≤ r := (one_le_div (sub_pos.mpr hm)).mpr (by linarith only [hl])
  have he : r * (1-L) = 1-threshold k := div_mul_cancel₀ _ (sub_pos.mpr hm).ne'
  let H := purePT a
  have hh : H.IsHermitian := pt_hermitian (ket_pos _).isHermitian
  have tr : H.trace = 1 := (trace_pt _).trans (unit_trace (diagv_norm ha))
  have ht' : (H*Q).trace.re ≤ 1+t⁻¹ := h Q hp.proj a ha
  refine ⟨H + r • (W-H),⟨⟨?_,?_,hp.proj,?_⟩,?_,?_⟩⟩
  · apply hh.add
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,conjTranspose_sub,hp.herm.eq,hh.eq]
  · rw [trace_add,trace_smul,trace_sub,hp.trace,tr,sub_self,smul_zero,add_zero]
  · rw [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,trace_add,Complex.add_re,tr_real_scale,
      trace_sub,Complex.sub_re]
    linarith only [hp.score,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (ht'.trans ht.le))]
  · have h0 : rowPT H *ᵥ diagv a = diagv a := by
      rw [show H=purePT a from rfl,purePT,pt_involutive,ket_vector,diagv_norm ha,one_smul]
    rw [pt_delta,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,h0,hp.eigen]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul]
    have he' : (r:ℂ) * (1-L) = 1-(threshold k:ℂ) := by exact_mod_cast he
    linear_combination -(diagv a j)*he'
  · intro x y hz
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_sub,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
    change 0 ≤ (_ ⬝ᵥ purePT a *ᵥ _).re + r * ((_ ⬝ᵥ W *ᵥ _).re - (_ ⬝ᵥ purePT a *ᵥ _).re)
    rw [pure_prod_zero hz,zero_add,sub_zero]
    exact mul_nonneg (by linarith only [hr]) (hp.block.2 _ _)

end
end Wave.Edge

#print axioms Wave.Edge.extrapolate
