import ShortSlack
import ChartFrame

/-!
A three-step terminal branch reaching the axial support threshold cannot
start on the root line when its first point has a predecessor within three
steps of the root. All comparisons include their equality cases.
-/
open V13.Separation V13.Shell
noncomputable section
namespace V13.FanCover

variable {K : Set E} {R A B C D T : E}

theorem threeOut (h : Walk K 0 3 R T) : walk3 R T 0 := by
  unfold walk3
  cases h with
  | @cons _ _ x _ _ e f =>
    cases f with
    | @cons _ _ y _ _ g h =>
      cases h with
      | @cons _ _ z _ _ k tail =>
        cases tail
        simp only [sub_zero] at e g k
        refine ⟨x,y,?_,?_,?_⟩
        · rw [weakEdge,sub_nonpos,real_inner_comm];exact e
        · rw [weakEdge,sub_nonpos,real_inner_comm];exact g
        rw [weakEdge,sub_nonpos,real_inner_comm];exact k

theorem threeAxial (h : Walk K 0 3 R T) : -inner ℝ R T ≤ ‖R‖^2/4 := by
  simpa using directThree (threeOut h)

theorem payFirst {ε : ℝ} (h : weakEdge R A ε) (e : weakEdge A B 0)
    (s : weakEdge B T 0) : -inner ℝ R T ≤ ‖R‖^2/4+ε/2 := by
  have u := sq_nonneg ‖(R-A)+(2:ℝ) • T‖
  have v := sq_nonneg ‖(2:ℝ) • B-A-(2:ℝ) • T‖
  rw [← real_inner_self_eq_norm_sq] at u v
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm R A,real_inner_comm R T,
    real_inner_comm A T,real_inner_comm A B,real_inner_comm B T] at u v
  norm_num [norm_smul] at u v
  rw [weakEdge,real_inner_comm R A] at h
  rw [weakEdge,real_inner_comm A B] at e
  rw [weakEdge,real_inner_comm B T] at s
  linarith only [h,e,s,u,v]

theorem axialSize (nr : R ≠ 0) (low : ‖R‖^2 ≤ -3*inner ℝ R T) : ‖R‖/3 ≤ ‖T‖ := by
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr nr)).mp
  linarith only [low,(abs_le.mp (abs_real_inner_le_norm R T)).1]

def axialRatio (R B : E) := inner ℝ R B/‖R‖^2
def sideways (R B : E) := B - axialRatio R B • R

theorem axialSizeRatio (nr : R ≠ 0) : |axialRatio R B| * ‖R‖ ≤ ‖B‖ := by
  have p := norm_pos_iff.mpr nr
  rw [axialRatio,abs_div,abs_of_pos (sq_pos_of_pos p),div_mul_eq_mul_div,
    div_le_iff₀ (sq_pos_of_pos p)]
  linarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm R B) p.le]

theorem sideMixed (R B A : E) :
    inner ℝ B A ≤ axialRatio R B*inner ℝ R A + ‖sideways R B‖*‖A‖ := by
  have e := (le_abs_self _).trans (abs_real_inner_le_norm (sideways R B) A)
  rw [sideways,inner_sub_left,real_inner_smul_left] at e
  unfold sideways
  linarith only [e]

theorem nonnegativeSide (nr : R ≠ 0) (small : ‖B‖ ≤ ‖R‖)
    (ahead : 0 ≤ axialRatio R B) (back : Walk K 0 3 B T)
    (low : ‖R‖^2 ≤ -3*inner ℝ R T) :
    ‖R‖/6 ≤ ‖sideways R B‖ := by
  obtain ⟨A,C,h,e,s⟩ := threeOut back
  have le : ‖A‖ ≤ ‖B‖ := by
    apply stepRadius
    rwa [weakEdge,sub_nonpos,real_inner_comm] at h
  have up : axialRatio R B ≤ 1 := by
    have q := axialSizeRatio (B:=B) nr
    rw [abs_of_nonneg ahead] at q
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr nr)).mp (by rw [one_mul];exact q.trans small)
  have hA : ‖A‖^2 ≤ inner ℝ B A := by rwa [weakEdge,sub_nonpos,real_inner_comm] at h
  have ub := hA.trans (sideMixed R B A)
  rcases le_total 0 (inner ℝ R A) with nn|nn
  · have step : weakEdge R A (‖sideways R B‖*‖R‖) := by
      rw [weakEdge,real_inner_comm R A]
      linarith only [ub,mul_le_mul_of_nonneg_right up nn,
        mul_le_mul_of_nonneg_left (le.trans small) (norm_nonneg (sideways R B))]
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr nr)).mp
    linarith only [payFirst step e s,low]
  have hTC : ‖T‖ ≤ ‖C‖ := by
    apply stepRadius
    rwa [weakEdge,sub_nonpos,real_inner_comm] at s
  have hCA : ‖C‖ ≤ ‖A‖ := by
    apply stepRadius
    rwa [weakEdge,sub_nonpos,real_inner_comm] at e
  have l := (axialSize nr low).trans (hTC.trans hCA)
  have pos := norm_pos_iff.mpr nr
  have ap : 0 < ‖A‖ := by linarith only [pos,l]
  apply (mul_le_mul_iff_left₀ ap).mp
  linarith only [ub,mul_nonpos_of_nonneg_of_nonpos ahead nn,mul_le_mul_of_nonneg_right l ap.le,
    sq_nonneg ‖A‖]

theorem negativeSide (nr : R ≠ 0) (before : Walk K 0 3 R A)
    (step : canStep A B) (behind : axialRatio R B ≤ 0) (large : ‖R‖/3 ≤ ‖B‖) :
    ‖R‖/36 ≤ ‖sideways R B‖ := by
  have ar : ‖A‖ ≤ ‖R‖ := by simpa using walkRadius before
  have bx := axialSizeRatio (B:=B) nr
  rw [abs_of_nonpos behind] at bx
  have u := mul_le_mul_of_nonneg_right bx (norm_nonneg R)
  have y := mul_le_mul_of_nonpos_left (threeAxial before) behind
  have z := mul_le_mul_of_nonneg_left ar (norm_nonneg (sideways R B))
  rw [canStep,real_inner_comm B A] at step
  have b := step.trans (sideMixed R B A)
  have gap := mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ ‖B‖-‖R‖/4 by
    linarith only [large,norm_nonneg R])
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr nr)).mp
  linarith only [b,u,y,z,gap,mul_le_mul_of_nonneg_right large (norm_nonneg R)]

theorem transverse (nr : R ≠ 0) (before : Walk K 0 3 R A)
    (step : canStep A B) (back : Walk K 0 3 B T) (low : ‖R‖^2 ≤ -3*inner ℝ R T) :
    ‖R‖/36 ≤ ‖sideways R B‖ := by
  rcases le_total (axialRatio R B) 0 with behind|ahead
  · exact negativeSide nr before step behind ((axialSize nr low).trans (by simpa using walkRadius back))
  have small := (stepRadius step).trans (by simpa using walkRadius before : ‖A‖ ≤ ‖R‖)
  linarith only [nonnegativeSide nr small ahead back low,norm_nonneg R]

end V13.FanCover
#print axioms V13.FanCover.payFirst
#print axioms V13.FanCover.nonnegativeSide
#print axioms V13.FanCover.negativeSide
#print axioms V13.FanCover.transverse
