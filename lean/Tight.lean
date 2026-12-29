import Soundness
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom Wave.SOS
noncomputable section

/-- The rational thresholds leave strictly positive slack for p = 4, 5.
    Even equality at the algebraic threshold is impossible when L < 1. -/
theorem strict4 : price 5 < 1+t4⁻¹ := by
  have h := t4_bracket.2
  have he : 0 < t4 := by linarith [t4_pos]
  rw [← sub_lt_iff_lt_add',lt_inv_comm₀] <;> norm_num [price,cash] <;> linarith
theorem strict5 : price 4 < 1+t5⁻¹ := by
  have h := t5_bracket.2
  have he : 0 < t5 := by linarith [t5_pos]
  rw [← sub_lt_iff_lt_add',lt_inv_comm₀] <;> norm_num [price,cash] <;> linarith

theorem extrapolate_equal {k : ℕ} {W Q : Op} {a : Shape} {L t : ℝ}
    (ha : ShapeOK a) (hp : Angular k W Q a L) (h : PureUpper k t)
    (ht : 1+t⁻¹ ≤ (W*Q).trace.re) (hm : L<1) (hl : threshold k ≤ L) :
    ∃ X, EdgeTest k X Q a := by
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
    linarith only [hp.score,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (ht'.trans ht))]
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


theorem forbid_equal {k : ℕ} {bands : List Band} {W Q : Op} {a : Shape} {L t : ℝ}
    (h : Complete k bands) (hn : ∀ B ∈ bands, 0 ≤ B.lo) (hu : PureUpper k t)
    (hs : ShapeOK a) (hp : Angular k W Q a L) (ht : 1+t⁻¹ ≤ (W*Q).trace.re)
    (hm : L<1) (hw : ∃ B ∈ bands, window k B (purity W) L) : False := by
  obtain ⟨B,hB,hw⟩ := hw
  obtain ⟨D,m,hc,hr⟩ := h.1 B hB
  rcases cap_alternative (fast_ok hc) hs with ⟨he,hi⟩|⟨r,hr',hm'⟩
  · have h0 : threshold k ≤ L := by
      rw [threshold,div_le_iff₀ (step_pos k),mul_comm,← he]
      exact hw.1
    obtain ⟨X,hx⟩ := extrapolate_equal hs hp hu ht hm h0
    obtain ⟨V,M,hf⟩ := h.2
    exact inner_excludes hf X Q a hx hs hi
  · exact all_rows hr W Q hp.toCommon hp.block hp.commute hw.2.2 r hr'
      (correct_nonneg hs hp hw (hn B hB) hm')

theorem hits4 {T L : ℝ} (r : Req R4 T L) (hu : L<1) :
    ∃ B ∈ sectors4, window 5 B T L := by
  have hl := level4 r
  have ht' := r.hi
  rcases le_total L (94/100) with e|e
  · refine ⟨band41,by decide,?_⟩
    norm_num [window,band41,den,stepP]
    exact ⟨by linarith only [hl], by linarith only [e],ht'⟩
  · refine ⟨band42,by decide,?_⟩
    norm_num [window,band42,den,stepP]
    exact ⟨by linarith only [e], by linarith only [hu],ht'⟩

theorem hits5 {T L : ℝ} (r : Req R5 T L) (hu : L<1) :
    ∃ B ∈ sectors5, window 4 B T L := by
  have hfirst := level50 r
  rcases le_total L (780/1000) with hhi|hl50
  · have hy : T ≤ 755/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level51 r e.le)
    refine ⟨band50,by decide,?_⟩
    norm_num [window,band50,den,stepP]
    exact ⟨by linarith only [hfirst],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (795/1000) with hhi|hl51
  · have hy : T ≤ 788/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level52 r e.le)
    refine ⟨band51,by decide,?_⟩
    norm_num [window,band51,den,stepP]
    exact ⟨by linarith only [hl50],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (801/1000) with hhi|hl52
  · have hy : T ≤ 806/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level53 r e.le)
    refine ⟨band52,by decide,?_⟩
    norm_num [window,band52,den,stepP]
    exact ⟨by linarith only [hl51],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (805/1000) with hhi|hl53
  · have hy : T ≤ 821/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level54 r e.le)
    refine ⟨band53,by decide,?_⟩
    norm_num [window,band53,den,stepP]
    exact ⟨by linarith only [hl52],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (808/1000) with hhi|hl54
  · have hy : T ≤ 835/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level55 r e.le)
    refine ⟨band54,by decide,?_⟩
    norm_num [window,band54,den,stepP]
    exact ⟨by linarith only [hl53],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (811/1000) with hhi|hl55
  · have hy : T ≤ 847/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level56 r e.le)
    refine ⟨band55,by decide,?_⟩
    norm_num [window,band55,den,stepP]
    exact ⟨by linarith only [hl54],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (813/1000) with hhi|hl56
  · have hy : T ≤ 854/1000 := le_of_not_gt fun e => (not_lt_of_ge hhi) (level57 r e.le)
    refine ⟨band56,by decide,?_⟩
    norm_num [window,band56,den,stepP]
    exact ⟨by linarith only [hl55],by linarith only [hhi],by linarith only [hy]⟩
  rcases le_total L (920/1000) with hhi|hl57
  · have hy : T ≤ 1000/1000 := by norm_num; exact r.hi
    refine ⟨band57,by decide,?_⟩
    norm_num [window,band57,den,stepP]
    exact ⟨by linarith only [hl56],by linarith only [hhi],by linarith only [hy]⟩
  refine ⟨band58,by decide,?_⟩
  norm_num [window,band58,den,stepP]
  exact ⟨by linarith only [hl57],by linarith only [hu],by linarith only [r.hi]⟩

end
end Wave.Edge
#print axioms Wave.Edge.forbid_equal
#print axioms Wave.Edge.hits4
#print axioms Wave.Edge.hits5
