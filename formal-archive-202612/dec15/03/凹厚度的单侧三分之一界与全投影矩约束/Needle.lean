import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Needle
theorem covariance (m v : ℝ) (h : 3*v ≤ m*(1-m)) :
    2*m*(1-m) ≤ 3*(m-m^2-v) := by linarith

theorem tent (m : ℝ) :
   3*(m-(m-1/6))-2*m*(1-m) = 2*(m-1/2)^2 := by ring

theorem tangent (m r : ℝ) (hm : 0 < m) (hr : 0 < r) :
   (1-1/(3*r)+m/(6*r^2))-(1-1/(6*m)) = (m-r)^2/(6*m*r^2) := by
  field_simp
  ring

theorem lift (a b m r : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hr : 1/3 ≤ r) (hs : r ≤ 1/2) :
    a + (b-a)*(1-1/(3*r)+m/(6*r^2)) ≤
      1-1/(3*r)+(a+(b-a)*m)/(6*r^2) := by
  have hp : 0 < r := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hb)
    (mul_nonneg hp.le (show 0 ≤ 3*r-1 by linarith))
  have h2 := mul_nonneg ha (show 0 ≤ 1-2*r by linarith)
  field_simp
  linarith

theorem tilt (a s c : ℝ) (ha : a ≠ 0) (hs : s ≠ 0) (hc : c^2-s^2 = 1) :
    let m := (1+c/s-1/a)/2
    let v := (1/a^2-1/s^2)/4
    2*a^2*s^2*(m*(1-m)-3*v) = a^2+a*s*c-2*s^2 := by
  dsimp
  field_simp
  linarith [congrArg (fun r : ℝ => a^2*r) hc]

theorem cap (b x y : ℝ) (h : 2*(b-x) ≤ 3*(b-y)) : 3*y-2*x ≤ b := by linarith

theorem deficit (r q : ℝ) (hr : 0 < r) (h : q ≤ 1-1/(6*r)) :
    1/6 ≤ r*(1-q) := by
  have h' : 1/(6*r) ≤ 1-q := by linarith
  have hp : 0 < 6*r := by linarith
  linarith [(div_le_iff₀ hp).mp h']

#print axioms covariance
#print axioms tent
#print axioms tangent
#print axioms lift
#print axioms tilt
#print axioms cap
#print axioms deficit
end Needle
