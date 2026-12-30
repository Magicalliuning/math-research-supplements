import NearFace
import NearLocal
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

/-- Positive definite contact points with the displayed residual are not
    limit points of aligned obstructions. -/
theorem outside {A W : Op} {R : ℝ} (he : Extremal A W R) (hp : A.PosDef)
    (hw : PureDual W) : ¬ Scar A := by
  rintro ⟨Z,H,a,L,hZ,⟨hh,hu⟩,ha,hl,hb⟩
  have hz := le_antisymm hb.first (bp_sep hZ.1 he.state)
  have hzw := he.unique hZ hz
  subst Z
  have hi := identify ha hb.eigen (by linarith [hl.1]) hw
  subst W
  have hs := second_pos ha hp hz
  have hn : H≠0 := by
    intro e
    simp [purity,e] at hu
  exact (strict_pair ha (shape_first ha).ne' hs.ne' hh hb.kill hb.tests hn he).not_ge hb.rest

theorem outside_kernel {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op}
    (hp : IsProjection p P) (hk : SingularAt P r) : ¬ Scar (rayState p r P) := by
  obtain ⟨v,hu,hv⟩ := hk
  have hr := at_positive h
  have hd : (1+r • P).PosDef := PosDef.one.add_posSemidef ((project_pos hp.1 hp.2.1).smul hr.le)
  have H : (rayState p r P).PosDef := hd.smul (by positivity)
  exact outside (at_density h hp hu hv) H ⟨_,hu,rfl⟩

theorem strictly_before {p : ℕ} {t r : ℝ} {P : Op}
    (ht : 0 ≤ t) (h : t<r) (he : Sep (1+r • P))
    {W : Op} (hw : Normal W) : 0 < (W*rayState p t P).trace.re := by
  have hn := bp_sep hw.1 he
  rw [eval_fixed hw] at hn
  rw [rayState,Matrix.mul_smul,tr_real_scale,eval_fixed hw]
  apply mul_pos (by positivity)
  apply pos_of_mul_pos_right _ (show 0≤r from le_trans ht h.le)
  linarith only [h,mul_nonneg ht hn]

theorem outside_segment {p : ℕ} {t r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    (ht : t ∈ Set.Icc (0:ℝ) r) (hf : FaceLaw p r) (he : AllSep p r) :
    ¬ Scar (rayState p t P) := by
  have hs := he P hp.1 hp.2.1 hp.2.2
  intro hb
  have hb0 := hb
  obtain ⟨W,H,a,L,hw,_,_,_,hh⟩ := hb
  rcases ht.2.eq_or_lt with ht'|ht'
  · subst t
    have hr := at_positive h
    have hn := hh.first
    rw [rayState,Matrix.mul_smul,tr_real_scale] at hn
    have ht0 : (W*(1+r • P)).trace.re ≤ 0 :=
      nonpos_of_mul_nonpos_right hn (by positivity)
    obtain ⟨v,hv,_,hv0⟩ := (hf P hp W ⟨hw,le_antisymm ht0 (bp_sep hw.1 hs)⟩).1
    exact outside_kernel h hp ⟨v,hv,hv0⟩ hb0
  exact (strictly_before (p:=p) ht.1 ht' hs hw).not_ge hh.first

end
end Wave.Near
#print axioms Wave.Near.outside
#print axioms Wave.Near.outside_kernel
#print axioms Wave.Near.outside_segment

