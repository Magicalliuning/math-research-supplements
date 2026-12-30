import MarkedReach
import SupportCover

/-!
A forward and a backward quadratic reach bound constrain every
intermediate point on the same walk. A nonnegative multiplier combines
them without assuming a common plane for the positions.
-/
open Set
noncomputable section
namespace V13.FanCover

def shell (k : ℕ) (b s : ℝ) :=
  ∀ {ι : Type} {X : ι → E} {i j : ι}, walk X i j k →
    ‖X j-b • X i‖^2 ≤ s * ‖X i‖^2

theorem ballFromBound {k : ℕ} {a b c : ℝ} (test : Bound k a b c) (cp : 0 < c) :
    shell k b (4*a*c) := by
  intro ι X i j path
  let y := X j-b • X i
  let u := (2*c)⁻¹ • y
  have h := walkEnvelope path u a b c test
  have lo : inner ℝ u y ≤ a*‖X i‖^2+c*‖u‖^2 := by
    rw [show y=X j-b • X i by rfl,inner_sub_right,real_inner_smul_right]
    linarith only [h]
  unfold u at lo
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs] at lo
  field_simp at lo
  change ‖y‖^2 ≤ _
  linarith only [lo]

theorem fixedZero : shell 0 1 0 := by
  intro ι X i j h
  have eq {x y : E} (w : Walk (hull X) 0 0 x y) : x = y := by cases w;rfl
  rw [eq h];simp

theorem fixedOne : shell 1 (1/2) (1/4) := by
  have t : Bound 1 (1/4) (1/2) (1/4) :=
    transfer 1 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := @ballFromBound 1 _ _ _ t (by norm_num)
  norm_num at e
  exact @e

def curvature (a t l : ℝ) := 1+l*(a^2-t)
def offset (A B : E) (b a l : ℝ) := b • A + (l*a) • B

theorem combineBalls {A B C : E} {a b s t l : ℝ}
    (forward : ‖C-b • A‖^2 ≤ s*‖A‖^2) (backward : ‖B-a • C‖^2 ≤ t*‖C‖^2)
    (nn : 0 ≤ l) :
    curvature a t l*‖C‖^2-2*inner ℝ (offset A B b a l) C +
      ((b^2-s)*‖A‖^2+l*‖B‖^2) ≤ 0 := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm A C] at forward
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right] at backward
  rw [curvature,offset,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [forward,mul_le_mul_of_nonneg_left backward nn]

theorem intersectionBall {A B C : E} {a b s t l : ℝ}
    (forward : ‖C-b • A‖^2 ≤ s*‖A‖^2) (backward : ‖B-a • C‖^2 ≤ t*‖C‖^2)
    (nn : 0 ≤ l) (pos : 0 < curvature a t l) :
    ‖curvature a t l • C-offset A B b a l‖^2 ≤
      ‖offset A B b a l‖^2-curvature a t l*((b^2-s)*‖A‖^2+l*‖B‖^2) := by
  have e := mul_le_mul_of_nonneg_left (combineBalls forward backward nn) pos.le
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_comm (offset _ _ _ _ _) C]
  linarith only [e]

variable {ι : Type} {X : ι → E} {i j h k : ι} {m n p : ℕ}

theorem intermediate (first : walk X i j m) (last : walk X j k n)
    {a b s t l : ℝ} (left : shell m b s) (right : shell n a t)
    (nn : 0 ≤ l) (pos : 0 < curvature a t l) :
    ‖curvature a t l • X j-offset (X i) (X k) b a l‖^2 ≤
      ‖offset (X i) (X k) b a l‖^2-curvature a t l*((b^2-s)*‖X i‖^2+l*‖X k‖^2) :=
  intersectionBall (left first) (right last) nn pos

theorem followBall {W : E} {D q f g : ℝ} (dp : 0 < D) (fq : 0 ≤ q)
    (near : ‖D • X j-W‖^2 ≤ q^2) (tail : walk X j h p)
    (cap : shell p f (g^2)) (pf : 0 ≤ f) (pg : 0 ≤ g) (u : E) :
    D*inner ℝ u (X h) ≤ f*(inner ℝ u W+q*‖u‖)+g*‖u‖*(‖W‖+q) := by
  have dist := le_of_sq_le_sq near fq
  have est := (le_abs_self _).trans ((abs_real_inner_le_norm u (D • X j-W)).trans
      (mul_le_mul_of_nonneg_left dist (norm_nonneg u)))
  rw [inner_sub_right,real_inner_smul_right] at est
  have size : D*‖X j‖ ≤ ‖W‖+q := by
    have d := norm_sub_norm_le (D • X j) W
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos dp] at d
    linarith only [d,dist]
  have tailBound : ‖X h-f • X j‖ ≤ g * ‖X j‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact cap tail
  have t := (le_abs_self _).trans ((abs_real_inner_le_norm u (X h-f • X j)).trans
    (mul_le_mul_of_nonneg_left tailBound (norm_nonneg u)))
  rw [inner_sub_right,real_inner_smul_right] at t
  linarith only [mul_le_mul_of_nonneg_left t dp.le,mul_le_mul_of_nonneg_left size
    (mul_nonneg pg (norm_nonneg u)),mul_le_mul_of_nonneg_left est pf]

end V13.FanCover
#print axioms V13.FanCover.ballFromBound
#print axioms V13.FanCover.intermediate
#print axioms V13.FanCover.followBall
