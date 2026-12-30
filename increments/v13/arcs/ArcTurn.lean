import ArcGeometry

/-! Switch between the third and fourth marked point using the same
weak path. The split uses the normalized axial coordinate of point four. -/
open V13.ShortFan V13.Shell V13.FanCover V13.Separation
noncomputable section
namespace V13.Arc

def lateBox (b : ℤ) : Rect := ⟨b,S,0,S⟩
def earlyBox (b : ℤ) : Rect := ⟨-S,S+2*b,0,S⟩

theorem stepAxis {R A B : E} (near : ‖A‖ ≤ ‖R‖) (ok : canStep A B) :
    inner ℝ R A ≤ 2*inner ℝ R B + ‖R‖^2 := by
  have d : ‖A-(2:ℝ) • B‖ ≤ ‖A‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold canStep at ok
    linarith only [ok]
  have p := (le_abs_self _).trans ((abs_real_inner_le_norm R (A-(2:ℝ) • B)).trans
    (mul_le_mul_of_nonneg_left (d.trans near) (norm_nonneg _)))
  rw [inner_sub_right,real_inner_smul_right] at p
  linarith only [p]

theorem markX {F : Axes} {x y : ℝ} {B : E} (a : F.vec x y = (S:ℝ) • B) :
    (S:ℝ)*inner ℝ F.R B=x*‖F.R‖^2 := by
  have q := atMark (0,1,0) a
  norm_num [Axes.normDir,Axes.vec] at q
  exact q

variable {ι : Type} {X : ι → E} {r : ι} {A : ℕ → ι}
  {K : Set E} {L : E →ₗ[ℝ] E}

theorem forcedRadius (sp : Span X r A 3 0 4) (n : X r ≠ 0)
    (lo : V13.Separation.support X 0) : ‖X r‖/3 ≤ ‖X (A 3)‖ := by
  obtain ⟨i,hit⟩ := lo (X r) r
  rw [real_inner_self_eq_norm_sq] at hit
  have opp : ‖X r‖^2 ≤ -3*inner ℝ (X r) (X i) := by linarith only [hit]
  have no (w : walk X r i 3) : False := by
    linarith only [opp,threeAxial w,sq_pos_of_pos (norm_pos_iff.mpr n)]
  rcases sp.covered i with w|⟨j,_,lt,rfl⟩|w
  · exact (no (Walk.pad w (by decide))).elim
  · exact (no (Walk.pad (sp.chain lt.le) lt.le)).elim
  exact (axialSize n opp).trans (by simpa only [sub_zero] using walkRadius w)

theorem earlierBend {R A B : E} (n : R ≠ 0) (w : Walk K 0 3 R A)
    (ok : canStep A B) (far : inner ℝ R B < 0) (big : ‖R‖/3 ≤ ‖A‖) :
    0 < ‖sideways R A‖ := by
  apply norm_pos_iff.mpr
  intro e
  have eq := sub_eq_zero.mp (show A-axialRatio R A • R=0 from e)
  have sm : -1/4 ≤ axialRatio R A := by
    rw [axialRatio,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr n))]
    linarith only [threeAxial w]
  have neg : axialRatio R A ≤ 0 := by
    by_contra! pos
    rw [canStep,eq,real_inner_smul_left] at ok
    exact (mul_neg_of_pos_of_neg pos far).not_ge ((sq_nonneg _).trans ok)
  have len := congrArg norm eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos neg] at len
  linarith only [len,big,norm_pos_iff.mpr n,mul_le_mul_of_nonneg_right sm (norm_nonneg R)]

theorem switch (body : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (rad : radii X r)
    (before : Span X r A 3 0 4) (after : Span X r A 4 0 3)
    {b : ℤ} (neg : b ≤ 0) (early : EmptyCell 3 0 4 (earlyBox b))
    (late : EmptyCell 4 0 3 (lateBox b)) : False := by
  have n := sq_pos_of_pos (norm_pos_iff.mpr nz)
  rcases le_or_gt ((b:ℝ)*‖X r‖^2) ((S:ℝ)*inner ℝ (X r) (X (A 4))) with le|gt
  · have off := after.off nz lo (by decide) (by decide) (by decide)
    obtain ⟨F,x,y,root,a,box⟩ := axesOf nz (rad (A 4)) off
    obtain ⟨D,_,_,dx,dy⟩ := after.realize body same lo rad root a
    have e := markX a
    rw [root] at e
    apply late D
    rw [dx,dy]
    exact ⟨(mul_le_mul_iff_left₀ n).mp (le.trans_eq e),box.2⟩
  have neg' : (b:ℝ) ≤ 0 := by exact_mod_cast neg
  have far : inner ℝ (X r) (X (A 4)) < 0 :=
    neg_of_mul_neg_right (gt.trans_le (mul_nonpos_of_nonpos_of_nonneg neg' n.le)) posS.le
  have edge := after.step 3 (by decide)
  have off := earlierBend nz (before.chain le_rfl) edge far (forcedRadius before nz lo)
  obtain ⟨F,x,y,root,a,box⟩ := axesOf nz (rad (A 3)) off
  obtain ⟨D,_,_,dx,dy⟩ := before.realize body same lo rad root a
  have e := markX a
  rw [root] at e
  have small := stepAxis (R:=X r) (rad (A 3)) edge
  apply early D
  rw [dx,dy]
  refine ⟨box.1,?_,box.2.2⟩
  change x ≤ ((S+2*b:ℤ):ℝ)
  push_cast
  apply (mul_le_mul_iff_left₀ n).mp
  linarith only [e,gt,mul_le_mul_of_nonneg_left small posS.le]

end V13.Arc
#print axioms V13.Arc.stepAxis
#print axioms V13.Arc.markX
#print axioms V13.Arc.forcedRadius
#print axioms V13.Arc.earlierBend
#print axioms V13.Arc.switch
