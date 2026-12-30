import ShortFrame
import ArcMinimum

/-!
Eliminate one hidden intermediate position by a square. The weights
and all resulting coefficients stay integral, even when the quadratic
coefficient of the final endpoint has either sign.
-/
open V13.ShortFan V13.Shell
namespace V13.Arc

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  t : ℤ
  den : ℤ

def Row.next (g : Row) (z b c : ℤ) : Row :=
  let u := g.den*z
  ⟨4*g.t*g.a-g.b^2-g.c^2,2*u*g.b+4*g.t*g.den*b,
    2*u*g.c+4*g.t*g.den*c,4*g.t*u-u^2,4*g.t*g.den⟩

noncomputable section
def limb (F : Axes) (b c : ℤ) (X : E) :=
  (b:ℝ)*inner ℝ F.R X+(c:ℝ)*inner ℝ F.V X

def Row.eval (g : Row) (F : Axes) (X : E) :=
  (g.a:ℝ)*‖F.R‖^2+limb F g.b g.c X+g.t*‖X‖^2

def Bounds (F : Axes) (X : E) (h : ℝ) (g : Row) :=
  0 < g.den ∧ g.eval F X ≤ g.den*h

variable {F : Axes} {X Y : E} {h x y : ℝ} {g : Row} {z : ℤ} {T : Rect}

theorem square (F : Axes) (g : Row) (r : ℝ) (X Y : E) :
    0 ≤ (g.b^2+g.c^2:ℝ)*‖F.R‖^2+r^2*‖Y‖^2-2*r*limb F g.b g.c Y +
      4*g.t*(limb F g.b g.c X-r*inner ℝ X Y+g.t*‖X‖^2) := by
  have eq (A : E) : inner ℝ (F.vec g.b g.c) A = limb F g.b g.c A := by
    rw [Axes.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left];rfl
  have q := sq_nonneg ‖(F.vec g.b g.c - r • Y)+(2*(g.t:ℝ)) • X‖
  rw [norm_add_sq_real,norm_sub_sq_real,F.size,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_right,eq,
    real_inner_smul_right,inner_sub_left,eq,real_inner_smul_left,real_inner_comm X Y] at q
  linarith only [q]

theorem Bounds.next (old : Bounds F X h g) (step : canStep X Y)
    (pos : 0 < g.t) (nn : 0 ≤ z) (b c : ℤ) :
    Bounds F Y (h+limb F b c Y) (g.next z b c) := by
  have gd := old.1
  have tp : 0 < (g.t:ℝ) := by exact_mod_cast pos
  have zp : 0 ≤ (z:ℝ) := by exact_mod_cast nn
  have dp : 0 < (g.den:ℝ) := by exact_mod_cast gd
  have r0 : 0 ≤ (g.den:ℝ)*z := mul_nonneg dp.le zp
  have prev := old.2
  rw [Row.eval] at prev
  constructor
  · change 0 < 4*g.t*g.den
    positivity
  have sqr := square F g ((g.den:ℝ)*z) X Y
  have cmp := mul_le_mul_of_nonneg_left (show ‖Y‖^2 ≤ inner ℝ X Y from step) r0
  have cc := mul_le_mul_of_nonneg_left (add_le_add prev cmp) (show 0 ≤ 4*(g.t:ℝ) by positivity)
  simp only [Row.eval,Row.next,limb,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_pow]
  unfold limb at cc sqr
  linarith only [cc,sqr]

theorem Bounds.finish (old : Bounds F X h g) (eq : F.vec x y = (S:ℝ) • X)
    (cover : T.has x y) (check : bottom T g.a g.b g.c g.t = true) : 0 ≤ h := by
  have q := boxMin cover check
  have v : (S:ℝ)*limb F g.b g.c X = ((g.b:ℝ)*x+g.c*y)*‖F.R‖^2 := by
    have a := atMark (0,g.b,g.c) eq
    simp only [Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left] at a
    exact a
  have size := F.size x y
  rw [eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at size
  have lo : 0 ≤ g.eval F X := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos posS)).mp
    rw [Row.eval]
    linarith only [mul_nonneg q (sq_nonneg ‖F.R‖),congrArg (fun r : ℝ => (S:ℝ)*r) v,
      congrArg (fun r : ℝ => (g.t:ℝ)*r) size]
  have gd : 0 < (g.den:ℝ) := by exact_mod_cast old.1
  exact nonneg_of_mul_nonneg_right (lo.trans old.2) gd

end
end V13.Arc
#print axioms V13.Arc.square
#print axioms V13.Arc.Bounds.next
#print axioms V13.Arc.Bounds.finish
