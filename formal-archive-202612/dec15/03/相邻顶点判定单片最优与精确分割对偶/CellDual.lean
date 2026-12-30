import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CellDual

-- The end values of an affine weight along a segment are 1 and a.
theorem segment (a c u : ℝ) :
 -c + (c+u-2*c*(a-1))/2 + (2*(c+u)*(a-1)-c*(a-1)^2)/3 +
   (c+u)*(a-1)^2/4 =
 (u*(1+2*a+3*a^2) - c*(3+2*a+a^2))/12 := by ring

theorem wing (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : u*(1+2*a+3*a^2) = 3+2*a+a^2) :
    8 < 9*(2*a+b+1)*(u-1/3) := by
  have hd : 0 < 1+2*a+3*a^2 := by nlinarith
  have he' : 3*(u-1/3)*(1+2*a+3*a^2) = 4*(a+2) := by linarith
  apply lt_of_mul_lt_mul_right _ hd.le
  calc
    8*(1+2*a+3*a^2) < 12*(2*a+b+1)*(a+2) := by nlinarith [mul_nonneg ha hb]
    _ = _ := by
      rw [show 12*(2*a+b+1)*(a+2) = 3*(2*a+b+1)*(4*(a+2)) by ring, ← he']
      ring

theorem triangle (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u*(1+2*a+3*a^2) = 3+2*a+a^2)
    (hv : v*(1+2*b+3*b^2) = 3+2*b+b^2) :
    4/9 < (-1+u+v)*(1+a+b)-1+u*a+v*b := by
  linarith [wing a b u ha hb hu, wing b a v hb ha hv]

theorem segmentPos (a u : ℝ) (ha : 0 ≤ a)
    (hu : u*(1+2*a+3*a^2) = 3+2*a+a^2) : 1/3 < u := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+2*a+3*a^2 by nlinarith)
  linarith

-- Moving a vertical step to the right multiplies the old numerator term
-- by an increasing ratio, and adds a strictly negative term.
theorem ratio (x y h : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hh : 0 < h) :
    (x/(x+h))^5 ≤ (y/(y+h))^5 := by
  have hx' : 0 < x+h := by linarith
  have hy' : 0 < y+h := by linarith
  apply pow_le_pow_left₀ (div_nonneg hx.le hx'.le)
  exact (div_le_div_iff₀ hx' hy').mpr (by nlinarith)

theorem move (w t h b a : ℝ) (hw : 0 < w) (ht : 0 < w+t)
    (hh : 0 < h) (hb : 0 < b) (ha : 0 < a) :
    (-b*t-a*h)/(w+t+h)^5 < (w/(w+h))^5*((-b*t)/(w+t)^5) := by
  have hi : 0 < (w+t+h)^5 := pow_pos (by linarith) _
  have hj : 0 < (w+t)^5 := pow_pos ht _
  calc
    _ < (-b*t)/(w+t+h)^5 := by
      exact div_lt_div_of_pos_right (sub_lt_self _ (mul_pos ha hh)) hi
    _ = ((w+t)/(w+t+h))^5*((-b*t)/(w+t)^5) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := by
      rcases le_total t 0 with h | h
      · exact mul_le_mul_of_nonneg_right (ratio (w+t) w _ ht (by linarith) hh)
          (div_nonneg (by nlinarith) hj.le)
      · exact mul_le_mul_of_nonpos_right (ratio w (w+t) _ hw (by linarith) hh)
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hj.le)

#print axioms segment
#print axioms wing
#print axioms triangle
#print axioms segmentPos
#print axioms ratio
#print axioms move
end CellDual
