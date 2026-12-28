import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
The logarithm (base two) of the elementary overlap majorant for a random
3-uniform clique, after discarding the factorial denominator. The real cubic
has a useful explicit secant gap throughout the overlap interval.
-/
namespace Erdos564OverlapEnvelope

noncomputable def exponent (loss x : ℝ) : ℝ := x * loss + x*(x-1)*(x-2)/6

theorem secant_gap (loss a b x : ℝ) :
    (b-x)*exponent loss a + (x-a)*exponent loss b - (b-a)*exponent loss x =
      (b-a)*(x-a)*(b-x)*(x+a+b-3)/6 := by
  unfold exponent
  ring

theorem maximum_at_ends {loss a b x : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    exponent loss x ≤ max (exponent loss a) (exponent loss b) := by
  have gap : 0 ≤ (b-a)*(x-a)*(b-x)*(x+a+b-3)/6 := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hax))
      (sub_nonneg.mpr hxb)) (by linarith)
  rw [← secant_gap loss a b x] at gap
  let M := max (exponent loss a) (exponent loss b)
  have haM : exponent loss a ≤ M := le_max_left _ _
  have hbM : exponent loss b ≤ M := le_max_right _ _
  have e1 := mul_le_mul_of_nonneg_left haM (sub_nonneg.mpr hxb)
  have e2 := mul_le_mul_of_nonneg_left hbM (sub_nonneg.mpr hax)
  change exponent loss x ≤ M
  apply le_of_not_gt
  intro h
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)
  nlinarith only [gap,e1,e2,hp]

end Erdos564OverlapEnvelope
