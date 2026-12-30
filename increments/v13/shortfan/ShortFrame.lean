import ShortProof
import EightWindow

/-! Recover a plane frame from a two-step mark. All lengths are measured
relative to the designated root, without dividing by a projected area. -/
open V13.Shell V13.Separation V13.FanCover Set
noncomputable section
namespace V13.ShortFan

theorem posS : 0 < (S:ℝ) := by norm_num [S]

variable {ι : Type} {X : ι → E} {r m : ι} {F : Axes}
  {A B : E} {x y : ℝ} {l : Plane} {K : Set E}

theorem offAxis (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (p : walk X r m 2)
    (cov : ∀ i, walk X r i 2 ∨ walk X m i 3) :
    0 < ‖sideways (X r) (X m)‖ := by
  obtain ⟨i,h⟩ := lo (X r) r
  rw [real_inner_self_eq_norm_sq] at h
  have hit : ‖X r‖^2 ≤ -3*inner ℝ (X r) (X i) := by linarith only [h]
  rcases cov i with first|last
  · linarith only [hit,threeAxial (Walk.pad first (show 2 ≤ 3 by decide)),
      sq_pos_of_pos (norm_pos_iff.mpr nz)]
  exact (div_pos (norm_pos_iff.mpr nz) (by norm_num : (0:ℝ)<36)).trans_le
    (transverse nz (Walk.pad p (by decide))
      (show canStep (X m) (X m) by rw [canStep,real_inner_self_eq_norm_sq]) last hit)

theorem axesOf (nz : A ≠ 0) (le : ‖B‖ ≤ ‖A‖) (off : 0 < ‖sideways A B‖) :
    ∃ (F : Axes) (x y : ℝ), F.R = A ∧ F.vec x y = (S:ℝ) • B ∧ domain.has x y := by
  let a := axialRatio A B
  let W := sideways A B
  let b := ‖W‖/‖A‖
  have pa := norm_pos_iff.mpr nz
  have pb : 0 < b := div_pos off pa
  have e : inner ℝ A W = 0 := by
    rw [show W=B-a • A from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,show a=inner ℝ A B / ‖A‖^2 from rfl,
      div_mul_cancel₀ _ (sq_pos_of_pos pa).ne',sub_self]
  let V := b⁻¹ • W
  have ort : inner ℝ A V=0 := by rw [show V=b⁻¹ • W from rfl,real_inner_smul_right,e,mul_zero]
  have len : ‖V‖ = ‖A‖ := by
    rw [show V=b⁻¹ • W from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pb),
      ← div_eq_inv_mul,div_eq_iff pb.ne',mul_comm ‖A‖ b,show b=‖W‖/‖A‖ from rfl,div_mul_cancel₀ _ pa.ne']
  let F : Axes := ⟨A,V,nz,ort,by rw [len]⟩
  have mark : F.vec a b = B := by
    change a • A + b • b⁻¹ • W = _
    rw [smul_inv_smul₀ pb.ne',show W=B-a • A from rfl,add_sub_cancel]
  have sq : (a^2+b^2)*‖A‖^2 = ‖B‖^2 := (F.size a b).symm.trans (by rw [mark])
  have bound : a^2+b^2 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos pa)).mp
    rw [one_mul,sq]
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have aa := abs_le.mp (show |a| ≤ 1 from by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs];linarith only [bound,sq_nonneg b])
  have bb : b ≤ 1 := le_of_sq_le_sq (by linarith only [bound,sq_nonneg a]) zero_le_one
  refine ⟨F,(S:ℝ)*a,(S:ℝ)*b,rfl,?_,?_⟩
  · rw [Axes.vec,mul_smul,mul_smul,← smul_add,← Axes.vec,mark]
  change ((-S:ℤ):ℝ) ≤ _ ∧ _ ≤ (S:ℝ) ∧ ((0:ℤ):ℝ) ≤ _ ∧ _ ≤ (S:ℝ)
  push_cast
  refine ⟨?_,?_,mul_nonneg posS.le pb.le,?_⟩
  · simpa using mul_le_mul_of_nonneg_left aa.1 posS.le
  · simpa using mul_le_mul_of_nonneg_left aa.2 posS.le
  simpa using mul_le_mul_of_nonneg_left bb posS.le

def Axes.height (F : Axes) (l : Plane) := aff (l.1*‖F.R‖^2) (F.normDir l)

theorem rootVec (F : Axes) : F.vec S 0 = (S:ℝ) • F.R := by simp [Axes.vec]

theorem heightPath {k : ℕ} (bound : safe F k l x y) (a : F.vec x y = (S:ℝ) • A)
    (w : Walk K 0 k A B) : 0 ≤ F.height l B := by
  obtain ⟨f,hit,ok⟩ := transport w
  have h := bound f ok
  rw [a,map_smul,hit,real_inner_smul_right] at h
  apply (mul_le_mul_iff_right₀ posS).mp
  rw [Axes.height,aff]
  linarith only [h]

theorem atMark (l : Plane) (a : F.vec x y = (S:ℝ) • B) :
    (S:ℝ)*inner ℝ (F.normDir l) B = ((l.2.1:ℝ)*x+l.2.2*y)*‖F.R‖^2 := by
  rw [← real_inner_smul_right,← a,Axes.normDir,F.product]

theorem markFits (p : Walk K 0 2 F.R B) (a : F.vec x y = (S:ℝ) • B)
    (bound : safe F 2 l S 0) : 0 ≤ (l.1:ℝ)*S+l.2.1*x+l.2.2*y := by
  have h := heightPath bound (rootVec F) p
  rw [Axes.height,aff] at h
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr F.nz))).mp
  linarith only [atMark l a,mul_nonneg posS.le h]

end V13.ShortFan
#print axioms V13.ShortFan.offAxis
#print axioms V13.ShortFan.axesOf
#print axioms V13.ShortFan.heightPath
#print axioms V13.ShortFan.markFits
