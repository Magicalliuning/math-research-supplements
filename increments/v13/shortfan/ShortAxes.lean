import CapBalls
import ShortRect

/-! Parametrizing a plane through the root and the intermediate mark.
A support inequality true for every admissible linear map at each of
the four corners remains true everywhere in the closed rectangle. -/
noncomputable section
namespace V13.ShortFan
open V13.Shell Set

structure Axes where
  R : E
  V : E
  nz : R ≠ 0
  ort : inner ℝ R V = 0
  eq : ‖V‖^2 = ‖R‖^2

def Axes.vec (F : Axes) (x y : ℝ) := x • F.R + y • F.V
def Axes.normDir (F : Axes) (l : Plane) := F.vec l.2.1 l.2.2

theorem Axes.product (F : Axes) (a b x y : ℝ) :
    inner ℝ (F.vec a b) (F.vec x y) = (a*x+b*y)*‖F.R‖^2 := by
  simp only [vec,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,F.eq,real_inner_comm F.R F.V,F.ort]
  ring

theorem Axes.size (F : Axes) (x y : ℝ) :
    ‖F.vec x y‖^2 = (x^2+y^2)*‖F.R‖^2 := by
  rw [← real_inner_self_eq_norm_sq,F.product,sq x,sq y]

def safe (F : Axes) (k : ℕ) (l : Plane) (x y : ℝ) :=
  ∀ f : E →ₗ[ℝ] E, (∀ A, Walk univ 0 k A (f A)) →
    0 ≤ (l.1:ℝ)*S*‖F.R‖^2 + inner ℝ (F.normDir l) (f (F.vec x y))

variable {F : Axes} {l : Plane} {k : ℕ} {x y u v w : ℝ}

theorem wholeRect {T : Rect} (ok : T.has x y) (h : T.atFour (safe F k l)) :
    safe F k l x y := by
  intro f hf
  have eq (a b : ℝ) : inner ℝ (F.normDir l) (f (F.vec a b)) =
      inner ℝ (F.normDir l) (f F.R)*a + inner ℝ (F.normDir l) (f F.V)*b := by
    rw [Axes.vec,map_add,map_smul,map_smul,inner_add_right,
      real_inner_smul_right,real_inner_smul_right]
    ring
  have p (a b : ℝ) (hh : safe F k l a b) :
      0 ≤ (l.1:ℝ)*S*‖F.R‖^2 + inner ℝ (F.normDir l) (f F.R)*a +
        inner ℝ (F.normDir l) (f F.V)*b := by
    rw [add_assoc,← eq]
    exact hh f hf
  rw [eq,← add_assoc]
  apply linearTest ok
  exact ⟨p _ _ h.1,p _ _ h.2.1,p _ _ h.2.2.1,p _ _ h.2.2.2⟩

theorem safeBall (F : Axes) (cap : Cap k u v w)
    (nn : 0 ≤ l.1*w*(S:ℝ)+u*(l.2.1*x+l.2.2*y))
    (sqb : v^2*((l.2.1:ℝ)^2+(l.2.2:ℝ)^2)*(x^2+y^2) ≤
      (l.1*w*(S:ℝ)+u*(l.2.1*x+l.2.2*y))^2) :
    safe F k l x y := by
  intro f path
  let A := F.vec x y
  let Y := F.normDir l
  let d := (l.1:ℝ)*w*S+u*(l.2.1*x+l.2.2*y)
  have le : ‖Y‖ * (v*‖A‖) ≤ d*‖F.R‖^2 := by
    have d0 : 0 ≤ d := nn
    apply le_of_sq_le_sq _ (by positivity)
    unfold Y A Axes.normDir
    rw [mul_pow,mul_pow,mul_pow,F.size,F.size]
    change _ ≤ d^2 * _
    calc
      _ = (v^2*((l.2.1:ℝ)^2+(l.2.2:ℝ)^2)*(x^2+y^2))*(‖F.R‖^2)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sqb (sq_nonneg _)
  have small := (abs_le.mp ((abs_real_inner_le_norm Y (w • f A-u • A)).trans
    ((mul_le_mul_of_nonneg_left (cap.2 (path A)) (norm_nonneg Y)).trans le))).1
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right] at small
  have ip : inner ℝ Y A = ((l.2.1:ℝ)*x+l.2.2*y)*‖F.R‖^2 := F.product _ _ _ _
  rw [ip] at small
  change 0 ≤ _ + inner ℝ Y (f A)
  unfold d at small
  apply (mul_le_mul_iff_right₀ cap.1).mp
  linarith only [small]

end V13.ShortFan
#print axioms V13.ShortFan.wholeRect
#print axioms V13.ShortFan.safeBall
