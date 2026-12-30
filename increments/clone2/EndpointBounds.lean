import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Endpoint elimination with certified lower and upper comparisons.
The two projections are the projection onto the duplicated mixed space and
the negative spectral projection of the single-test reflection, respectively.
All ambient inner products are real, including on realified complex spaces. -/
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E →ₗ[ℝ] E
  idem : ∀ x, f (f x) = f x
  symm : ∀ x y, ⟪f x, y⟫ = ⟪x, f y⟫

def en (x : E) : ℝ := ⟪x,x⟫

theorem nonneg (x : E) : 0 ≤ en x := by rw [en, real_inner_self_eq_norm_sq]; positivity

theorem scale (s : ℝ) (x : E) : en (s • x) = s^2 * en x := by
  rw [en, en, real_inner_smul_left, real_inner_smul_right]
  ring

theorem diff (x y : E) : en (x-y) = en x + en y - 2*⟪x,y⟫ := by
  rw [en, en, en, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
  ring

theorem orth (P : Projector E) (x : E) : ⟪P.f x,x⟫ = en (P.f x) := by
  rw [en, P.symm x (P.f x), P.idem, P.symm]

theorem contract (P : Projector E) (x : E) : en (P.f x) ≤ en x := by
  have h := nonneg (P.f x-x)
  rw [diff, orth] at h
  linarith only [h]

variable (P D : Projector E) (b : ℝ) (z : E) (c : ℝ)

/-- The expression to bound above by zero. Here b is beta, not beta minus 1/d. -/
def score (D : Projector E) (b : ℝ) (z : E) (c : ℝ) (y : E) :=
  4 * ⟪y,z⟫ - (b-1) * en y - 2 * en (D.f y) - c

def trial (P : Projector E) (b : ℝ) (z v : E) : E :=
  (2/(b-1)) • P.f (z-v)

def cap (P : Projector E) (b : ℝ) (z : E) (c : ℝ) (v : E) :=
  (b-1) * en (trial P b z v) + 2 * en v - c

def residual (P D : Projector E) (b : ℝ) (z v : E) : E :=
  D.f (trial P b z v) - v

theorem admissible (v : E) : P.f (trial P b z v) = trial P b z v := by
  rw [trial, map_smul, P.idem]

theorem completion (hb : 1 < b) {v y : E} (hv : D.f v = v) (hy : P.f y = y) :
    cap P b z c v - score D b z c y =
      (b-1) * en (y - trial P b z v) + 2 * en (D.f y - v) := by
  have he : ⟪y,trial P b z v⟫ = 2/(b-1) * (⟪y,z⟫ - ⟪y,v⟫) := by
    rw [trial,real_inner_smul_right,← P.symm,hy,inner_sub_right]
  rw [cap,score,diff,diff,he,D.symm,hv]
  have hn : b-1 ≠ 0 := by linarith
  field_simp
  ring

theorem width (hb : 1 < b) {v : E} (hv : D.f v = v) :
    cap P b z c v - score D b z c (trial P b z v) = 2 * en (residual P D b z v) := by
  rw [completion P D b z c hb hv (admissible P b z v), sub_self]
  simp [en,residual]

theorem upper (hb : 1 < b) {v y : E} (hv : D.f v = v) (hy : P.f y = y) :
    score D b z c y ≤ cap P b z c v := by
  rw [← sub_nonneg,completion P D b z c hb hv hy]
  exact add_nonneg (mul_nonneg (by linarith) (nonneg _)) (mul_nonneg (by norm_num) (nonneg _))

/-- Keep the part of the two error squares forced by the residual. -/
theorem retained (hb : 1 < b) {v y : E} (hv : D.f v = v) (hy : P.f y = y) :
    2 * (b-1) * en (residual P D b z v) ≤
      (b+1) * (cap P b z c v - score D b z c y) := by
  rw [completion P D b z c hb hv hy]
  let h := y - trial P b z v
  let k := D.f y - v
  have he : residual P D b z v = k - D.f h := by
    unfold h k residual
    rw [map_sub]
    abel
  have hs := nonneg ((2 : ℝ) • k - (-(b-1)) • D.f h)
  rw [diff,scale,scale,real_inner_smul_left,real_inner_smul_right] at hs
  rw [he,diff]
  change _ ≤ (b+1)*((b-1)*en h + 2*en k)
  have hm := mul_le_mul_of_nonneg_left (contract D h)
    (show 0 ≤ (b+1)*(b-1) by nlinarith)
  linarith only [hs,hm]

end Clone2.Bounds
