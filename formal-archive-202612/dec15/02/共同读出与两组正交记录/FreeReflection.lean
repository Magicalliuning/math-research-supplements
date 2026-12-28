import Mathlib
namespace FreeReflection

theorem t_range (s : ℝ) (hs : s^3 - 2*s^2 - 17*s + 2 = 0) (hl : 5 < s) :
    48/125 ≤ 2/s ∧ 2/s ≤ 77/200 := by
  have hx : 5197/1000 < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s^2+(3197/1000)*s-4/10 by nlinarith)]
  have hu : s < 26/5 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s^2+(16/5)*s-9/25 by nlinarith)]
  exact ⟨(le_div_iff₀ (by linarith : 0 < s)).2 (by linarith),
    (div_le_iff₀ (by linarith : 0 < s)).2 (by linarith)⟩

theorem even_complete (w t h r b x y a d : ℝ) (hw : w^2=2)
    (hh : h=a+d+2*r) :
    b-2*w*t*x+4*t^2*r =
      b-2*w*t*x+(w*t)^2*h-2*t^2*y+2*t^2*(y-a-d) := by
  rw [mul_pow, hw, hh]
  ring

theorem odd_rotation (a b c d : ℝ) :
    (a+d)*(b+c)-(a-d)*(b-c) = 2*(a*c+b*d) := by ring

theorem odd_positive (x2 u2 z2 w2 xu xz uw : ℝ) (he : z2=w2) :
    2*xu - (-x2-u2+3*(xz+uw)+3/2*z2-15/4*w2) =
      x2+u2+2*xu - 3*(xz+uw)+9/4*z2 := by rw [he]; ring

theorem odd_negative (x v : ℝ) :
    -2*x*v - (-1/2*x^2-2*v^2) = (x-2*v)^2/2 := by ring

#print axioms t_range
#print axioms even_complete
#print axioms odd_rotation
#print axioms odd_positive
#print axioms odd_negative
end FreeReflection
