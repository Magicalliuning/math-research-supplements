import NearTests
import BallGeometry
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

/-- An aligned obstruction, weakened to closed conditions so it persists
    under a limit. H is the normalized part transverse to the top projector. -/
structure BadAt (X W H : Op) (a : Shape) (L : ℝ) : Prop where
  eigen : rowPT W *ᵥ diagv a = (L:ℂ) • diagv a
  kill : H *ᵥ diagv a=0
  tests : Tests a H
  first : (W*X).trace.re≤0
  rest : (rowPT H*X).trace.re≤0

def Scar (X : Op) : Prop := ∃ (W H : Op) (a : Shape) (L : ℝ),
  Normal W ∧ (H.IsHermitian ∧ purity H=1) ∧ ShapeOK a ∧ L ∈ Set.Icc (1/9:ℝ) 1 ∧
    BadAt X W H a L

theorem max_eigen {Y : Op} (hy : Normal Y) :
    ∃ (L : ℝ) (v : Vec), L ∈ Set.Icc (1/9:ℝ) 1 ∧ star v ⬝ᵥ v=1 ∧ Y *ᵥ v=(L:ℂ) • v := by
  obtain ⟨U,e,s,h⟩ := sorted_exists hy.1.1
  have a := sorted_totals h
  refine ⟨s (e 0),colV U (e 0),⟨?_,?_⟩,unit_col h.un _,?_⟩
  · have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show s (e i)≤s (e 0) from h.sorted (Fin.zero_le i))
    rw [← a.1,hy.2,Complex.one_re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
    norm_num at b
    linarith
  · have b := Finset.single_le_sum (f:=fun i : Nine => (s (e i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    rw [← a.2.1] at b
    nlinarith only [b,trace_normal hy]
  · rw [h.out,model_eigen h.un]

theorem restricted_tail {a : Shape} {Y : Op} (hy : BP Y) (L : ℝ) :
    Restricted a (Y - L • ket (diagv a)) := by
  intro x y he
  rw [prod,Matrix.sub_mulVec,Matrix.smul_mulVec,ket_vector,as_dot,he,zero_smul,smul_zero,sub_zero]
  exact hy.2 x y

theorem test_scale {H : Op} {a : Shape} (hr : Restricted a H)
    {b : ℝ} (hb : 0≤b) : Restricted a (b • H) := by
  intro x y he
  rw [prod,← trace_form,Matrix.smul_mul,tr_real_scale,trace_form]
  exact mul_nonneg hb (hr _ _ he)

theorem make_scar {X W : Op} {a : Shape} {L : ℝ}
    (hX : PPT X) (hw : Normal W) (ha : ShapeOK a) (hl : L ∈ Set.Icc (1/9:ℝ) 1)
    (he : rowPT W *ᵥ diagv a=(L:ℂ) • diagv a) (hn : (W*X).trace.re<0) :
    Scar X := by
  let V := ket (diagv a)
  let T := rowPT W-L • V
  have ht : T.IsHermitian := (normal_pt hw).1.1.sub (herm_scale (ket_pos _).isHermitian L)
  have hk : T *ᵥ diagv a=0 := by
    rw [show T=rowPT W-L • ket (diagv a) from rfl,
      Matrix.sub_mulVec,Matrix.smul_mulVec,he,ket_vector,diagv_norm ha,one_smul]
    ext i
    simp [Complex.real_smul]
  have hneg : (rowPT T*X).trace.re<0 := by
    rw [pt_bilinear,show T=rowPT W-L • V from rfl,Matrix.sub_mul,trace_sub,Complex.sub_re,
      pt_bilinear,pt_involutive,Matrix.smul_mul,tr_real_scale]
    have h0 : 0 ≤ (V*rowPT X).trace.re := positive_pair (ket_pos _) hX.2
    linarith only [hn,mul_nonneg (show 0 ≤ L by linarith [hl.1]) h0]
  have h0 : 0 < purity T := by
    by_contra! hh
    have h1 := zero_energy ht hh
    rw [h1,pt_bilinear,zero_mul,trace_zero,Complex.zero_re] at hneg
    exact (lt_irrefl _) hneg
  let b := (√(purity T))⁻¹
  have hb : 0<b := by unfold b; positivity
  refine ⟨W,b • T,a,L,hw,⟨herm_scale ht b,?_⟩,ha,hl,he,?_,?_,hn.le,?_⟩
  · rw [energy_scale,show b=(√(purity T))⁻¹ from rfl,inv_pow,Real.sq_sqrt h0.le,
        inv_mul_cancel₀ h0.ne']
  · rw [Matrix.smul_mulVec,hk,smul_zero]
  · exact (test_scale (restricted_tail (normal_pt hw).1 L) hb.le).tests
  · rw [pt_bilinear,Matrix.smul_mul,tr_real_scale,← pt_bilinear]
    exact mul_nonpos_of_nonneg_of_nonpos hb.le hneg.le

end
end Wave.Near
#print axioms Wave.Near.max_eigen
#print axioms Wave.Near.make_scar

