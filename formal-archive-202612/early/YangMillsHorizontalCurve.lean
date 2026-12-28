import Mathlib

namespace YangMillsHorizontalCurve
open Real

/-- The actual homogeneous fundamental SU(2) spatial Wilson action per site
on the horizontal curve with the first two angles varied oppositely. -/
noncomputable def action (a t : ℝ) : ℝ :=
  2*((sin (a+t)*sin (a-t))^2+
    (sin (a/2))^2*((sin (a+t))^2+(sin (a-t))^2))

theorem action_increment (a t : ℝ) : action a t - action a 0 =
    4*((sin (a/2))^2*cos (2*a)-(sin a)^2)*(sin t)^2+2*(sin t)^4 := by
  have e : sin (a+t)*sin (a-t) = (sin a)^2-(sin t)^2 := by
    rw [sin_add,sin_sub]
    linear_combination (sin a)^2*(sin_sq_add_cos_sq t) - (sin t)^2*(sin_sq_add_cos_sq a)
  have f : (sin (a+t))^2+(sin (a-t))^2 =
      2*(sin a)^2+2*cos (2*a)*(sin t)^2 := by
    rw [sin_add,sin_sub,cos_two_mul]
    linear_combination 2*(sin a)^2*(sin_sq_add_cos_sq t) - 2*(sin t)^2*(sin_sq_add_cos_sq a)
  simp only [action,add_zero,sub_zero,e,f]
  ring

theorem coefficient_neg (a : ℝ) (ha : 0<cos a) (hc : cos a<1) :
    (sin (a/2))^2*cos (2*a)-(sin a)^2<0 := by
  have h : (sin (a/2))^2=(1-cos a)/2 := by
    have aux := cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at aux
    linarith [sin_sq_add_cos_sq (a/2)]
  rw [h,cos_two_mul]
  have aux : (sin a)^2=1-(cos a)^2 := by linarith [sin_sq_add_cos_sq a]
  rw [aux,show (1-cos a)/2*(2*(cos a)^2-1)-(1-(cos a)^2)=
    (1-cos a)*((cos a)^2-cos a-3/2) by ring]
  exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith [mul_pos ha (sub_pos.mpr hc)])

end YangMillsHorizontalCurve
