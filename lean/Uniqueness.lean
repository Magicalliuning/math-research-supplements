import Rigid
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Edge Wave.Witness
noncomputable section

theorem purity_pure {W : Op} (hw : PureDual W) : purity W = 1 := by
  obtain ⟨v,hv,rfl⟩ := hw
  have hs : ket v*ket v=ket v := by
    rw [ket_square (a:=1) (by simpa using hv),one_smul]
  rw [purity_pt,purity,hs,unit_trace hv,Complex.one_re]

def avgW (U V : Op) : Op := (1/2:ℝ) • (U+V)

theorem avgW_normal {U V : Op} (hu : Normal U) (hv : Normal V) : Normal (avgW U V) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold avgW IsHermitian
    rw [conjTranspose_smul,star_trivial,conjTranspose_add,hu.1.1.eq,hv.1.1.eq]
  · intro x y
    rw [← trace_form,avgW,Matrix.smul_mul,tr_real_scale,Matrix.add_mul,
        trace_add,Complex.add_re,trace_form,trace_form]
    exact mul_nonneg (by norm_num) (add_nonneg (hu.1.2 x y) (hv.1.2 x y))
  · rw [avgW,trace_smul,trace_add,hu.2,hv.2,Complex.real_smul]
    norm_num

theorem avg_purity (U V : Op) :
    purity (U-V) + 4*purity (avgW U V) = 2*(purity U+purity V) := by
  simp only [purity,avgW,Matrix.smul_mul,Matrix.mul_smul,tr_real_scale,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,trace_add,trace_sub,Complex.sub_re,Complex.add_re]
  ring

theorem unique_dual {k : ℕ} {r : ℝ} (h : Rigid k r) {Q U V : Op}
    (hq : Proj k Q) (hu : Normal U) (hv : Normal V)
    (h1 : 1+r⁻¹ ≤ (U*Q).trace.re) (h2 : 1+r⁻¹ ≤ (V*Q).trace.re) : U=V := by
  have he : 1+r⁻¹ ≤ (avgW U V*Q).trace.re := by
    rw [avgW,Matrix.smul_mul,tr_real_scale,Matrix.add_mul,trace_add,Complex.add_re]
    linarith only [h1,h2]
  have hp := purity_pure (h _ _ (avgW_normal hu hv) hq he)
  apply sub_eq_zero.mp
  apply zero_energy (hu.1.1.sub hv.1.1)
  linarith only [avg_purity U V,hp,trace_normal hu,trace_normal hv]

theorem face_proj {p : ℕ} {P : Op} (hp : p ≤ 9) (hP : IsProjection p P) :
    Proj (9-p) (1-P) := by
  obtain ⟨hh,hi,hr⟩ := hP
  refine ⟨isHermitian_one.sub hh,compl_idem hi,?_⟩
  rw [trace_sub,trace_one,Fintype.card_prod,Fintype.card_fin,trace_rank hh hi,hr,Nat.cast_sub hp]

theorem at_face {r : ℝ} {P W : Op} (hr : 0<r) (hw : Normal W)
    (he : (W*(1+r • P)).trace.re=0) :
    1+r⁻¹ ≤ (W*(1-P)).trace.re := by
  rw [Matrix.mul_add,mul_one,Matrix.mul_smul,trace_add,hw.2,Complex.add_re,Complex.one_re,
      tr_real_scale] at he
  rw [Matrix.mul_sub,mul_one,trace_sub,hw.2,Complex.sub_re,Complex.one_re]
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,mul_one,mul_inv_cancel₀ hr.ne']
  linarith only [he]

def Supporting (P : Op) (r : ℝ) (W : Op) :=
  Normal W ∧ (W*(1+r • P)).trace.re=0

/-- For a fixed rank-p projection there is at most one trace-one supporting
    block-positive witness. If it exists, it is a partial transpose of a
    unit pure state; its vector is a zero direction of the partial transpose. -/
def FaceLaw (p : ℕ) (r : ℝ) :=
  ∀ P : Op, IsProjection p P → ∀ W : Op, Supporting P r W →
    (∃ v : Vec, star v ⬝ᵥ v=1 ∧ W=rowPT (ket v) ∧
      rowPT (1+r • P) *ᵥ v = 0) ∧
    ∀ Z : Op, Supporting P r Z → Z=W

theorem face_law {p : ℕ} {r : ℝ} (hp : p ≤ 9) (hr : 0<r) (ha : AllPPT p r) (h : Rigid (9-p) r) :
    FaceLaw p r := by
  intro P hP W hw
  have hq := face_proj hp hP
  have ht := at_face hr hw.1 hw.2
  constructor
  · obtain ⟨v,hv,he⟩ := h _ _ hw.1 hq ht
    refine ⟨v,hv,he,?_⟩
    apply ((ha _ hP.1 hP.2.1 hP.2.2).2.dotProduct_mulVec_zero_iff _).mp
    rw [← trace_form,trace_mul_comm,← pt_bilinear,← he]
    apply Complex.ext
    · exact hw.2
    · exact (trace_real hw.1.1.1 (isHermitian_one.add (by
        unfold IsHermitian
        rw [conjTranspose_smul,star_trivial,hP.1.eq]))).symm
  · intro Z hz
    exact unique_dual h hq hz.1 hw.1 (at_face hr hz.1 hz.2) ht

end
end Wave
#print axioms Wave.unique_dual
#print axioms Wave.face_law
