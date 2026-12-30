import Six
import Tighten

namespace Pyramid
open Real Kernel
noncomputable def abscissa (r x : ℝ) := -r*cos x
noncomputable def area2 (R r x y : ℝ) := R*r*sin (y-x)

/-- Raw upper chains, with arbitrary radial slack and no tangency restriction.
Indices are length, final radius, final angle, twice the fan area, and
the sum of area weights times the two endpoint abscissas. -/
inductive Raw : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
| start {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : Raw 0 r 0 0 0
| add {n : ℕ} {R r x y B P : ℝ}
    (prev : Raw n R x B P)
    (hr : 0 < r) (hxy : x < y) (hy : y < π)
    (hord : abscissa R x < abscissa r y)
    (hblock : r ≤ R*cos (y-x)) :
    Raw (n+1) r y (B+area2 R r x y)
      (P+area2 R r x y*(abscissa R x+abscissa r y))

theorem raw_bounds {n : ℕ} {r x B P : ℝ} (c : Raw n r x B P) :
    0 < r ∧ r ≤ 1 ∧ 0 ≤ x ∧ x < π ∧ 0 ≤ B ∧ P ≤ B*(2*abscissa r x) := by
  induction c with
  | start hr hu => exact ⟨hr,hu,le_rfl,pi_pos,le_rfl,by simp⟩
  | @add n R r x y B P prev hr hxy hy horder hblock ih =>
    obtain ⟨hR,hR',hx,_,hB,hP⟩ := ih
    have hr' : r ≤ 1 :=
      hblock.trans ((mul_le_of_le_one_right hR.le (Real.cos_le_one _)).trans hR')
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < y-x by linarith) (by linarith)
    have hA : 0 < area2 R r x y := mul_pos (mul_pos hR hr) hs
    refine ⟨hr,hr',hx.trans hxy.le,hy,add_nonneg hB hA.le,?_⟩
    linarith only [hP,mul_nonneg hB (sub_nonneg.mpr horder.le),
      mul_nonneg hA.le (sub_nonneg.mpr horder.le)]

theorem raw_scale {n : ℕ} {r x B P : ℝ} (c : Raw n r x B P)
    {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    Raw n (l*r) x (l^2*B) (l^3*P) := by
  induction c with
  | start hr hu =>
    rw [mul_zero,mul_zero]
    exact .start (mul_pos hl hr) ((mul_le_of_le_one_left hr.le hl').trans hu)
  | @add n R r x y B P prev hr hxy hy horder hblock ih =>
    have horder' : abscissa (l*R) x < abscissa (l*r) y := by
      unfold abscissa at *
      linarith only [mul_lt_mul_of_pos_left horder hl]
    have hblock' : l*r ≤ l*R*cos (y-x) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hblock hl.le
    have he := Raw.add ih (mul_pos hl hr) hxy hy horder' hblock'
    have ha : l^2*(B+area2 R r x y) = l^2*B+area2 (l*R) (l*r) x y := by
      unfold area2;ring
    have hp : l^3*(P+area2 R r x y*(abscissa R x+abscissa r y)) =
        l^3*P + area2 (l*R) (l*r) x y * (abscissa (l*R) x+abscissa (l*r) y) := by
      unfold area2 abscissa; ring
    rw [ha,hp]
    exact he

theorem pad_start (n : ℕ) :
    ∃ F, Prefix n 0 F ∧ ∀ z, F.atZ z = 0 := by
  induction n with
  | zero => exact ⟨_,Prefix.start,fun z => by simp [Line.atZ,nullLine]⟩
  | succ n ih =>
    obtain ⟨F,hF,h⟩ := ih
    refine ⟨_,Prefix.add hF le_rfl le_rfl pi_pos.le (by norm_num),?_⟩
    intro z
    rw [line_step,h]
    simp

theorem append_moment (F : Line) (b T R r x y : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hp : 0 < cos (y-x))
    (ht : 0 ≤ sin (y-x)/cos (y-x)) (he : r = R*cos (y-x))
    (h : 0 < R^3*F.atZ (b/R) +
      (area2 R r x y * (abscissa R x+abscissa r y+b)+T)) :
    0 < r^3*(nextLine F (cos (y-x)) (sin (y-x)/cos (y-x))
      (cos x) (cos y) hp ht).atZ (b/r)+T := by
  rw [line_step]
  have hz : b/r*cos (y-x) = b/R := by rw [he];field_simp
  rw [hz]
  have hw := wedge_step (R^3*F.atZ (b/R)) R r (cos (y-x)) (sin (y-x))
    (cos x) (cos y) (b/r) hR hp (he.trans (mul_comm R _))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hR.ne')] at hw
  rw [← hw,mul_div_cancel₀ _ (pow_ne_zero 3 hr.ne'),div_mul_cancel₀ b hr.ne']
  unfold area2 abscissa at h
  linarith only [h]

#print axioms raw_bounds
#print axioms raw_scale
#print axioms pad_start
#print axioms append_moment
end Pyramid
