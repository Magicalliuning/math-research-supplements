import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Eliminate

theorem endpoint (t s : ℝ) :
    6*t^2*s^2+8*t*s^3+3*s^4 - t^4 = (3*s-t)*(s+t)^3 := by ring

theorem moving (s v r k : ℝ) :
    (1+(v+(s-v)*r))*(1+v)+k*((v+(s-v)*r)*(1+v)-v*(1+v+(s-v)*r)) =
      (1+v)^2+(s-v)*(1+v+k)*r := by ring

theorem mean (l : ℝ) (hl : 0 ≤ l) :
    4*(1/2+2*l/3+l^2/4) < 3*(1+l+l^2/3) := by linarith

theorem derivative (s v : ℝ) (hv : 0 < v) (hu : v ≤ 1/3) (hs : 1/3 < s) :
    0 < (1-3*v)/((3*s-1)*(s-v)) + 3/(1+s) - 3/(3*s+v) := by
  have hp : 0 < 3*s-1 := by linarith
  have hm : 0 < s-v := by linarith
  have hp' : 0 < 1+s := by linarith
  have hm' : 0 < 3*s+v := by linarith
  rcases lt_or_ge (2*s+v) 1 with h|h
  · have h1 : 2/(s-v) < (1-3*v)/((3*s-1)*(s-v)) := by
      apply (div_lt_div_iff₀ hm (mul_pos hp hm)).mpr
      linarith [mul_pos (show 0 < 1-3*v-2*(3*s-1) by linarith) hm]
    have h2 : 3/(3*s+v) < 2/(s-v) := by
      apply (div_lt_div_iff₀ hm' hm).mpr
      linarith
    linarith [div_pos (by norm_num : (0:ℝ)<3) hp']
  · have h1 : 3/(3*s+v) ≤ 3/(1+s) := by
      apply (div_le_div_iff₀ hm' hp').mpr
      linarith
    rcases lt_or_eq_of_le hu with hl|hl
    · linarith [div_pos (show 0 < 1-3*v by linarith) (mul_pos hp hm)]
    · have h2 : 3/(3*s+v) < 3/(1+s) := by
        apply (div_lt_div_iff₀ hm' hp').mpr
        linarith
      linarith [div_nonneg (show 0 ≤ 1-3*v by linarith) (mul_pos hp hm).le]

theorem bridge (s v m : ℝ) (hv : 0 < v) (hm : m ≤ 3/4) :
    m*(3*s+v) ≤ 3*(v+(s-v)*m) := by nlinarith

theorem rightIntegral (l d : ℝ) :
    12*l^2*((1+d/2)+2*l*(1/2+d/3)+l^2*(1/3+d/4)) +
       4*l-d = (1+l)^3*((4+3*d)*l-d) := by ring

theorem rightDerivative (l d : ℝ) :
    (3*l-2*(1+l))*((4+3*d)*l-d) + l*(1+l)*(4+3*d) =
    2*((4+3*d)*l^2-2*(1+d)*l+d) := by ring

theorem sectionData :
    ((2/5-1/3)/(1/3-1/5) : ℝ) = 1/2 ∧
    ((2/5-1/3)/(1/3+3/5) : ℝ) = 1/14 ∧
    ((2/5-1/3)/(1+1/3)*(1+(28/3)/(1+1/3)) : ℝ) = 2/5 := by norm_num

theorem tangent (l : ℝ) :
    27/10-9*l/5+9*l^2/4 = 117/50+9*(l-2/5)^2/4 := by ring

theorem coefficient :
    ((21/20:ℝ)^3/(117/50)) = 1029/2080 ∧
    (4/3:ℝ)^2*(1029/2080) < 1 ∧ (2/5:ℝ)*2<1 := by norm_num

theorem middle : (1+(28/3:ℝ)*(1/6-1/4)) = 2/9 := by norm_num
theorem summit : (1+(28/3:ℝ)*(2/7-1/4)) = 4/3 := by norm_num

theorem segments (q : ℝ) (hq : 0 < q) :
    1-8*q < 1-q/3 ∧ 1-q/3 < 1 ∧
    1+1/5-q/3*(1/5+3/5) = (1+1/5)*(1-2*q/9) ∧
    (1+1/5)*(1-2*q/9)+(1-8*q)*(2/5-1/5) = (1+2/5)*(1-4*q/3) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

theorem twoSteps (r h : ℝ) (hs : 2*r^2 ≤ r-h) : h ≤ 1/8 ∧ h < 1/5 := by
  constructor <;> nlinarith [sq_nonneg (r-1/4)]

#print axioms endpoint
#print axioms moving
#print axioms mean
#print axioms derivative
#print axioms bridge
#print axioms rightIntegral
#print axioms rightDerivative
#print axioms sectionData
#print axioms tangent
#print axioms coefficient
#print axioms middle
#print axioms summit
#print axioms segments
#print axioms twoSteps
end Eliminate
