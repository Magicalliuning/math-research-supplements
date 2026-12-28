import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Stretch

theorem area (s r z : ℝ) :
    s^2 + 2*s*(r-s)*(1+z) + (r-s)^2*(1+z) = r^2+(r^2-s^2)*z := by ring
theorem ratio (b t x : ℝ) :
    (1+b)*(t+x) + (b-x)*(1-t) = (1+x)*(b+t) := by ring
theorem moment (a : ℝ) :
    -a^2*a^2 + 4*a*a^3/3 - a^4/2 = -(a^4/6) := by ring
theorem growth (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (hu : t < 1) :
    (1+b)*t^2 < b+t := by
  linarith [mul_pos (sub_pos.mpr hu) (show 0 < b+(1+b)*t by nlinarith)]
theorem simplify (b t : ℝ) :
    (1+b)^2-(b+t)^2=(1-t)*(1+2*b+t) ∧
    1-t^4=(1-t)*(1+t)*(1+t^2) := by constructor <;> ring
theorem clamp (m z : ℝ) (hm : 1881/640 ≤ m)
    (hz : (m-1)^2*(1+z) ≤ m^2*z) : 19/25 < z := by
  apply lt_of_not_ge
  intro h
  have hi : 0 ≤ (m-1881/640)^2 := sq_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*m-1 by linarith)]
theorem gap (z : ℝ) (hz : 19/25 ≤ z) :
    6*(3/8:ℝ)^2 < (1+z)/(1+3/8)^2-z*(5/9)^4/(3/8+5/9)^2 := by
  norm_num
  linarith
theorem coefficient :
    ((1:ℝ)+3/8)*(19/20)/(1-5/9)=1881/640 ∧ (5:ℝ)/9=5*(1/3)/3 := by norm_num
theorem transfer (v b t : ℝ) (hv : v ≤ b) (ht : 5/9 ≤ t) :
    (t+b)*(v+5/9) ≤ (t+v)*(b+5/9) := by nlinarith
theorem ringCheck (c e : ℝ) (hc : 8/11 < c) (he : 0 < e) (hl : e < 1/10) :
    (1-c)^2+1/16 < c^2 ∧ (c-e)^2+e^2/4 < c^2 ∧ 0 < c*e-5*e^2/4 ∧
    (1-c)/c < 3/8 := by
  have h : 0 < c*e-5*e^2/4 := by nlinarith
  exact ⟨by linarith,by nlinarith,h,(div_lt_iff₀ (by linarith : 0 < c)).mpr (by linarith)⟩

#print axioms area
#print axioms ratio
#print axioms moment
#print axioms growth
#print axioms simplify
#print axioms clamp
#print axioms gap
#print axioms coefficient
#print axioms transfer
#print axioms ringCheck
end Stretch
