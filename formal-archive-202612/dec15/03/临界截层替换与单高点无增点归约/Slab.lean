import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Slab
-- The common bottom K has area A. m,n are its two mixed areas.
theorem residual (A s t X Y U V m n : ℝ) (hs : 0 < s) (ht : s ≤ t)
    (hm : n ≤ m)
    (hx : (t-s)^2*A+2*(t-s)*s*m+s^2*Y ≤ t^2*X)
    (hu : (t-s)^2*A+2*(t-s)*s*n+s^2*V = t^2*U) :
    s^2*(Y-V) ≤ t^2*(X-U) := by
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hs.le) (sub_nonneg.mpr hm)]

theorem primitive (a c : ℝ) :
    (a+c)^4/4-a*(a+c)^3/3 = (a+c)^3*(3*c-a)/12 := by ring

theorem cutoff (a c s m : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hb : 3*c ≤ a)
    (hs : 0 ≤ s) (hm : m ≤ s*((a+c)^4/4-a*(a+c)^3/3)) : m ≤ 0 := by
  rw [primitive a c] at hm
  apply le_trans hm
  exact mul_nonpos_of_nonneg_of_nonpos hs
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (add_nonneg ha.le hc) 3) (sub_nonpos.mpr hb)) (by norm_num))

noncomputable def moment (u v B M C : ℝ) :=
   (v-u)*((3*u+v)*B+2*(u+v)*M+(u+3*v)*C)/12
theorem chord (u v B M C : ℝ) :
   (v-u)*(u*B+(2*u*(M-B)+(v-u)*B)/2+
    (u*(B-2*M+C)+2*(v-u)*(M-B))/3+(v-u)*(B-2*M+C)/4) =
    moment u v B M C := by unfold moment; ring
theorem critical (a B M C : ℝ) :
   moment (-a) (a/3) B M C = -(a^2*(8*B+4*M)/27) := by unfold moment; ring
theorem apex (a h B M C : ℝ) :
   moment (-a) (a/3) B M C + moment (a/3) h C 0 0 =
    (h+a)*(3*h-a)*C/36 - a^2*(8*B+4*M)/27 := by unfold moment; ring

theorem span (a h B M C l w t : ℝ) (ha : 0 < a) (hh : a < 3*h)
    (hb : 0 ≤ B) (ht : 0 < t) (hm : l*t ≤ 2*M) (hc : C ≤ w*t)
    (hj : 0 ≤ moment (-a) (a/3) B M C + moment (a/3) h C 0 0) :
    8*a^2*l ≤ 3*(h+a)*(3*h-a)*w := by
  rw [apex] at hj
  apply le_of_mul_le_mul_right _ ht
  have p : 0 < (h+a)*(3*h-a) := mul_pos (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hc p.le, mul_le_mul_of_nonneg_left hm (sq_nonneg a),
    mul_nonneg (sq_nonneg a) hb]

#print axioms residual
#print axioms primitive
#print axioms cutoff
#print axioms chord
#print axioms critical
#print axioms apex
#print axioms span
end Slab
