import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Extend

def det (x u v y s t z a b : ℝ) :=
  x*(s*b-t*a)+u*(t*z-y*b)+v*(y*a-s*z)

-- Global height gauge on a normalized displacement from any apex.
theorem gauge (x u v y s t z a b c d k : ℝ) :
    det (k*x+c*u+d*v) u v (k*y+c*s+d*t) s t (k*z+c*a+d*b) a b =
    k * det x u v y s t z a b := by
  unfold det
  ring

-- The affine part of the heights has weighted sum -3.
theorem center {t Q : ℝ} (ht : 0 < t) :
    (-3 + Q/t = 1) ↔ Q = 4*t := by
  rw [show (-3 + Q/t = 1) ↔ Q/t = 4 by constructor <;> intro h <;> linarith]
  exact div_eq_iff ht.ne'

-- Two stationary points on the same closed affine span have equal values.
theorem stationary {a b c : ℝ} (h0 : b = 0) (h1 : 2*a+b=0) :
    a+b+c = c := by linarith

-- Interpolating between two feasible normalized volume tables.
theorem polar (l r p q a b : ℝ) :
    (l*p+r*q)*(l*a+r*b) =
    l^2*(p*a)+2*l*r*((p*b+q*a)/2)+r^2*(q*b) := by ring

-- An average of the ratios with a single common positive denominator.
theorem window {l r d e f a b c L U : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hd : 0 < l^2*d+2*l*r*e+r^2*f)
    (ha : L*d ≤ a ∧ a ≤ U*d) (hb : L*e ≤ b ∧ b ≤ U*e)
    (hc : L*f ≤ c ∧ c ≤ U*f) :
    L ≤ (l^2*a+2*l*r*b+r^2*c)/(l^2*d+2*l*r*e+r^2*f) ∧
    (l^2*a+2*l*r*b+r^2*c)/(l^2*d+2*l*r*e+r^2*f) ≤ U := by
  have hm : 0 ≤ 2*l*r := by nlinarith
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 (sq_nonneg l),
      mul_le_mul_of_nonneg_left hb.1 hm, mul_le_mul_of_nonneg_left hc.1 (sq_nonneg r)]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 (sq_nonneg l),
      mul_le_mul_of_nonneg_left hb.2 hm, mul_le_mul_of_nonneg_left hc.2 (sq_nonneg r)]

-- Polarized escape along one pair of axial control values.
theorem mix (x y X Y c t s : ℝ) :
    (t*x+s*X)*(t*(y-x)+s*(Y-X))+c*(t+s)^2 =
    t^2*(x*(y-x)+c)+t*s*(x*(Y-X)+X*(y-x)+2*c)+s^2*(X*(Y-X)+c) := by ring

-- Rescaling an affine function of the one remaining coordinate.
theorem ratio {a b D d x y : ℝ} (hne : D ≠ 0)
    (h : y = a + b*x) (hD : d = b*D) : y = a + (x/D)*d := by
  rw [hD,h]
  field_simp

#print axioms gauge
#print axioms center
#print axioms stationary
#print axioms polar
#print axioms window
#print axioms mix
#print axioms ratio
end Extend
