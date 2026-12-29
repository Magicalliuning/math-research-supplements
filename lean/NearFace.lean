import NearSpan
import ContactFace
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem split_positive {ι : Type} [Fintype ι] {Z W : Op} (hw : BP W) {f : ι → Op}
    (h : ∀ i, Sep (f i))
    (hr : ∀ i, (W*f i).trace.re=0 → 0≤(Z*f i).trace.re)
    (ht : (W*(∑ i,f i)).trace.re=0) : 0 ≤ (Z*(∑ i,f i)).trace.re := by
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum] at ht ⊢
  have he := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun i _ => bp_sep hw (h i))).mp ht
  exact Finset.sum_nonneg fun i hi => hr _ (he i hi)

theorem scalar_test {Z W X : Op} {s : ℝ} (hs : 0≤s)
    (hr : (W*X).trace.re=0 → 0≤(Z*X).trace.re) :
    (W*(s • X)).trace.re=0 → 0≤(Z*(s • X)).trace.re := by
  rw [Matrix.mul_smul,Matrix.mul_smul,tr_real_scale,tr_real_scale]
  intro h
  rcases mul_eq_zero.mp h with e|e
  · rw [e,zero_mul]
  exact mul_nonneg hs (hr e)

theorem tensor_test {Z W : Op} (hw : BP W) {A B : Mat}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hr : ∀ x y, (W*ket (tensorCol x y)).trace.re=0 → 0≤(Z*ket (tensorCol x y)).trace.re)
    (ht : (W*(A ⊗ₖ B)).trace.re=0) : 0≤(Z*(A ⊗ₖ B)).trace.re := by
  let e : I3 → Col := fun i j => (ha.isHermitian.eigenvectorUnitary : Mat) j i
  let f : I3 → Col := fun i j => (hb.isHermitian.eigenvectorUnitary : Mat) j i
  let a := ha.isHermitian.eigenvalues
  let b := hb.isHermitian.eigenvalues
  have eA : A = ∑ i, a i • ket (e i) := spectral_sum ha.isHermitian
  have eB : B = ∑ i, b i • ket (f i) := spectral_sum hb.isHermitian
  have E : A ⊗ₖ B = ∑ i, ∑ j, (a i * b j) • ket (tensorCol (e i) (f j)) := by
    rw [eA,eB]
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [kprod,kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
      Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [E] at ht ⊢
  have g (i j : I3) : 0 ≤ a i*b j := mul_nonneg (ha.eigenvalues_nonneg _) (hb.eigenvalues_nonneg _)
  have z (i j : I3) : Sep ((a i*b j) • ket (tensorCol (e i) (f j))) := by
    rw [kprod]; exact Sep.scale (g i j) (Sep.product (ket_pos _) (ket_pos _))
  exact split_positive hw (fun i => Cube.sep_sum _ _ (fun j _ => z i j))
    (fun i => split_positive hw (z i) (fun j => scalar_test (g i j) (hr _ _))) ht

theorem on_face {Z W X : Op} (hw : BP W) (hs : Sep X)
    (hr : ∀ x y, (W*ket (tensorCol x y)).trace.re=0 → 0≤(Z*ket (tensorCol x y)).trace.re)
    (ht : (W*X).trace.re=0) : 0≤(Z*X).trace.re := by
  induction hs with
  | product ha hb => exact tensor_test hw ha hb hr ht
  | add h1 h2 a b =>
    rw [Matrix.mul_add,trace_add,Complex.add_re] at ht ⊢
    exact add_nonneg (a (by linarith only [ht,bp_sep hw h1,bp_sep hw h2]))
       (b (by linarith only [ht,bp_sep hw h1,bp_sep hw h2]))
  | scale h _ f => exact scalar_test h f ht

theorem face_nonneg {a : Shape} {H X : Op} (ha : ShapeOK a)
    (hr : Restricted a H) (hs : Sep X) (ht : (purePT a*X).trace.re=0) :
    0 ≤ (rowPT H*X).trace.re := by
  have hn : Normal (purePT a) := normal_pt ⟨bp_pos (ket_pos _),unit_trace (diagv_norm ha)⟩
  apply on_face hn.1 hs _ ht
  intro x y hz
  rw [purePT,pt_bilinear,tensor_ket_pt,ket_trace,as_dot] at hz
  rw [pt_bilinear,tensor_ket_pt,trace_form]
  exact hr _ _ (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem strict_pair {a : Shape} {H A : Op} {R : ℝ} (ha : ShapeOK a)
    (h0 : a 0≠0) (h1 : a 1≠0) (hh : H.IsHermitian) (hk : H *ᵥ diagv a=0)
    (ht : Tests a H) (hn : H≠0) (he : Extremal A (purePT a) R) :
    0 < (rowPT H*A).trace.re := by
  have hp := strict_trace ha h0 h1 hh hk ht hn
  have f : (purePT a*(A-R • (1-purePT a))).trace.re=0 := by
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re,he.touch,Matrix.mul_smul,
      tr_real_scale,Matrix.mul_sub,mul_one,trace_sub,Complex.sub_re,he.normal.2,Complex.one_re]
    change 0 - R*(1-purity (purePT a))=0
    rw [he.full,sub_self,mul_zero,sub_self]
  have hg := face_nonneg ha (ht.restricted h0 h1) he.rest f
  have hz : (rowPT H*purePT a).trace=0 := by
    rw [purePT,pt_bilinear,pt_involutive,trace_form,hk,dotProduct_zero]
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,tr_real_scale,
    Matrix.mul_sub,mul_one,trace_sub,Complex.sub_re,hz,trace_pt,Complex.zero_re,sub_zero] at hg
  linarith only [hg,mul_pos he.good hp]

end
end Wave.Near
#print axioms Wave.Near.on_face
#print axioms Wave.Near.face_nonneg
#print axioms Wave.Near.strict_pair

