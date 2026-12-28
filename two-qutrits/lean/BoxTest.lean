import BoxRotation
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

/-- The extrapolation preserves the violation for the original effect,
    so the extrapolated witness can have a different peak projection. -/
theorem across {k : ℕ} (hk : Valid k) {W Q E : Op} {a : Shape} {L : ℝ}
    (ha : ShapeOK a) (hp : Angular k W Q a L) (hr0 : Effect k E)
    (hpt : PPT (target k E)) (ht : price k < (W*E).trace.re)
    (hm : L<1) (hl : threshold k ≤ L) :
    ∃ X P, EdgeTest k X P a := by
  let r := (1-threshold k)/(1-L)
  have hr : 1 ≤ r := (one_le_div (sub_pos.mpr hm)).mpr (by linarith only [hl])
  have he : r * (1-L) = 1-threshold k := div_mul_cancel₀ _ (sub_pos.mpr hm).ne'
  let H := purePT a
  have hh : H.IsHermitian := pt_hermitian (ket_pos _).isHermitian
  have tr : H.trace = 1 := (trace_pt _).trans (unit_trace (diagv_norm ha))
  have ht' : (H*E).trace.re ≤ price k := ppt_score hpt ha
  have hx : (H+r • (W-H)).IsHermitian := by
    apply hh.add
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,conjTranspose_sub,hp.herm.eq,hh.eq]
  have tx : (H+r • (W-H)).trace=1 := by
    rw [trace_add,trace_smul,trace_sub,hp.trace,tr,sub_self,smul_zero,add_zero]
  have sx : price k < ((H+r • (W-H))*E).trace.re := by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,trace_add,Complex.add_re,tr_real_scale,
      trace_sub,Complex.sub_re]
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (ht'.trans ht.le))]
  obtain ⟨P,hP,_,hQ⟩ := select_peak hk hr0 hx
  refine ⟨_,P,⟨⟨hx,tx,hP,sx.trans_le hQ⟩,?_,?_⟩⟩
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

theorem impossible {k : ℕ} (hk : Valid k) {bands : List Band} {W Q E : Op} {a : Shape} {L : ℝ}
    (h : Complete k bands) (hn : ∀ B ∈ bands, 0 ≤ B.lo)
    (hs : ShapeOK a) (hp : Angular k W Q a L) (hr : Effect k E)
    (hpt : PPT (target k E)) (ht : price k < (W*E).trace.re)
    (hm : L<1) (hw : ∃ B ∈ bands, window k B (purity W) L) : False := by
  obtain ⟨B,hB,hw⟩ := hw
  obtain ⟨D,m,hc,hrow⟩ := h.1 B hB
  rcases cap_alternative (fast_ok hc) hs with ⟨he,hi⟩|⟨r,hr',hm'⟩
  · have h0 : threshold k ≤ L := by
      rw [threshold,div_le_iff₀ (step_pos k),mul_comm,← he]
      exact hw.1
    obtain ⟨X,P,hx⟩ := across hk hs hp hr hpt ht hm h0
    obtain ⟨V,M,hf⟩ := h.2
    exact inner_excludes hf X P a hx hs hi
  · exact all_rows hrow W Q hp.toCommon hp.block hp.commute hw.2.2 r hr'
      (correct_nonneg hs hp hw (hn B hB) hm')

end
end Wave.Interval
#print axioms Wave.Interval.across
#print axioms Wave.Interval.impossible

