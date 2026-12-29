import NearBad
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem ppt_pull {X : Op} (h : PPT X) (U V : Mat) :
    PPT ((carrier U V)ᴴ * X * carrier U V) := by
  refine ⟨h.1.conjTranspose_mul_mul_same _,?_⟩
  rw [pt_pull]
  exact h.2.conjTranspose_mul_mul_same _

theorem exists_local {X : Op} (hp : PPT X) (ht : 0<X.trace.re) (hn : ¬ Sep X) :
    ∃ U V : Mat, ortho U ∧ ortho V ∧ Scar ((carrier U V)ᴴ*X*carrier U V) := by
  obtain ⟨W,hw,hh⟩ := dual_separation hp.1.isHermitian ht hn
  obtain ⟨L,v,hl,hu,he⟩ := max_eigen (normal_pt hw)
  obtain ⟨U,V,a,hU,hV,h1,h2,h3,h4⟩ := full_schmidt v
  have hc := carrier_ortho hU hV
  have a0 : ShapeOK a := ⟨h1,h2,by rw [← h3,hu,Complex.one_re]⟩
  have hy : Normal ((carrier U V)ᴴ*W*carrier U V) :=
    normal_action hw (conj_ortho hU) hV
  refine ⟨U,V,hU,hV,make_scar (ppt_pull hp U V) hy a0 hl ?_ ?_⟩
  · rw [pt_pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← h4,he,
      Matrix.mulVec_smul,h4,Matrix.mulVec_mulVec,(kron_ortho hU hV).1,one_mulVec]
  · rw [movepair hc,ortho_trace hc]
    exact hh

/-- Closed test at an endpoint supporting witness. -/
theorem identify {a : Shape} {W : Op} {L : ℝ} (ha : ShapeOK a)
    (he : rowPT W *ᵥ diagv a=(L:ℂ) • diagv a) (hl : 0<L)
    (hw : PureDual W) : W=purePT a := by
  obtain ⟨v,hv,rfl⟩ := hw
  rw [pt_involutive] at he
  have h := diagv_norm ha
  have hh : ket v *ᵥ (ket v *ᵥ diagv a) = ket v *ᵥ diagv a := by
    rw [Matrix.mulVec_mulVec,ket_square (a:=1) (by simpa using hv),one_smul]
  have e := congrArg (fun x => star (diagv a) ⬝ᵥ x) hh
  simp only [he,Matrix.mulVec_smul,dotProduct_smul,h,smul_eq_mul,mul_one] at e
  have ll : (L:ℂ) = 1 := mul_left_cancel₀ (show (L:ℂ)≠0 by exact_mod_cast hl.ne')
    (e.trans (mul_one _).symm)
  have hY : Normal (ket v) := ⟨bp_pos (ket_pos _),unit_trace hv⟩
  have hL : 1≤L := le_of_eq (by exact_mod_cast ll.symm)
  exact congrArg rowPT (pure_forced hY h he hL)

theorem second_pos {a : Shape} (ha : ShapeOK a) {A : Op} (hp : A.PosDef)
    (ht : (purePT a*A).trace.re=0) : 0 < a 1 := by
  by_contra! he
  have e1 := le_antisymm he (ha.pos 1)
  have e2 := le_antisymm ((ha.order (show (1:I3)≤2 by decide)).trans he) (ha.pos 2)
  have hv : purePT a=ket (diagv a) := by
    have e : diagv a=tensorCol ((Pi.single 0 1:Col)) ((a 0:ℂ) • (Pi.single 0 1:Col)) := by
      funext ⟨i,j⟩
      rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
        norm_num [indices,diagv,Pi.single_apply,tensorCol,e1,e2]
    have h0 : star ((Pi.single 0 1:Col))=(Pi.single 0 1:Col) := by
      funext i; simp [Pi.single_apply,apply_ite star]
    rw [purePT,e,tensor_ket_pt,h0]
  have hn : diagv a ≠ 0 := by
    intro h
    have q := diagv_norm ha
    simp [h] at q
  rw [hv,trace_mul_comm,trace_form] at ht
  have h := hp.dotProduct_mulVec_pos hn
  obtain ⟨h1,h2⟩ := Complex.nonneg_iff.mp h.le
  exact h.ne (Complex.ext ht.symm h2)

end
end Wave.Near
#print axioms Wave.Near.exists_local
#print axioms Wave.Near.identify
#print axioms Wave.Near.second_pos

