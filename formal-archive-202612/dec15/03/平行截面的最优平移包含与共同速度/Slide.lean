import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Slide
variable (s m d r q : ℝ)

theorem chord (f g : ℝ) (hr : 0 < r) (hg : g ≤ 1-r*f)
    (hm : 1-2*m*r ≤ g) : f ≤ 2*m := by nlinarith

theorem rescale (z t : ℝ) :
    (t+z)^2 - q*z*(t+z) = (t+z)*(t+(1-q)*z) := by ring

theorem negative :
    12*(1/2 + (2*m-2)/3 + (1-2*m+d)/4) + d*(r-1)*(r+3) =
    1+2*m+d*r*(r+2) := by ring

theorem positive :
    12*(s^2/2 + (2-q)*s^3/3+(1-q)*s^4/4) =
    6*s^2+4*(2-q)*s^3+3*(1-q)*s^4 := by ring

theorem collect
    (h : 1+2*m+d*r*(r+2) ≤ 6*s^2+4*(2-q)*s^3+3*(1-q)*s^4) :
    (1+4*s^3+3*s^4)*q+(2*m-q)+r*(r+2)*d ≤ 6*s^2+8*s^3+3*s^4-1 := by
  linarith

theorem sharp :
    1+4*s^3+3*s^4 = (1+s)^2*(1-2*s+3*s^2) ∧
    6*s^2+8*s^3+3*s^4-1 = (3*s-1)*(1+s)^3 := by
  constructor <;> ring

theorem main (hs : 0 < s) (hr : 1 ≤ r) (hd : 0 ≤ d)
    (hm : q ≤ 2*m) (h : 1+2*m+d*r*(r+2) ≤ 6*s^2+4*(2-q)*s^3+3*(1-q)*s^4) :
    q ≤ (3*s-1)*(1+s)/(1-2*s+3*s^2) := by
  have hden : 0 < 1-2*s+3*s^2 := by nlinarith [sq_nonneg (1-s)]
  have hq := collect s m d r q h
  rw [(sharp s).1,(sharp s).2] at hq
  apply (le_div_iff₀ hden).mpr
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < 1+s) 2)
  linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ r+2)) hd]

theorem low (ht : s < 1/2) :
    (3*s-1)*(1+s)/(1-2*s+3*s^2) < 1 := by
  apply (div_lt_iff₀ (show 0 < 1-2*s+3*s^2 by nlinarith [sq_nonneg (1-s)])).mpr
  linarith

theorem rectangle (hs : 1/3 ≤ s) (ht : s ≤ 1) :
    0 ≤ (3*s-1)*(1+s)/(1-2*s+3*s^2) ∧
    (3*s-1)*(1+s)/(1-2*s+3*s^2) ≤ (1+s)/s := by
  have hden : 0 < 1-2*s+3*s^2 := by nlinarith [sq_nonneg (1-s)]
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  · apply (div_le_div_iff₀ hden (by linarith : 0 < s)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-s) (by linarith : 0 ≤ 1+s)]

theorem velocity (H W V t c : ℝ)
    (h : (r-t)*H+t*W+r*t*V ≤ r*(1-c*t)*H) (ht : 0 < t) :
    W+r*V ≤ (1-c*r)*H := by
  apply le_of_mul_le_mul_left _ ht
  linarith

-- Convex slices alone do not imply the cross-layer bound.
theorem hourglass :
    (1+2*|(-1:ℝ)| = 3) ∧ (1+2*|(1:ℝ)| = 3) ∧ (1+2*|(0:ℝ)| < 3) ∧
    ((3*1-1)*(1+1)/(1-2*1+3*1^2) : ℝ) < 3 := by
  norm_num

theorem improvedChord :
    1-r*q-r*d*(1-r*q) = (1-r*q)*(1-r*d) := by ring

theorem gain (hq : q*s ≤ s+1) (hs : 0 < s) :
    s^3 ≤ 4*s^3+3*(1-q)*s^4 := by
  linarith [mul_le_mul_of_nonneg_right hq (pow_pos hs 3).le]

theorem eta (h : 1 ≤ s) (hh : s ≤ 3) :
    -1/s ≤ 2*(2-s)/(s^2-2*s+3) ∧ 2*(2-s)/(s^2-2*s+3) ≤ 1 := by
  have hd : 0 < s^2-2*s+3 := by nlinarith [sq_nonneg (s-1)]
  constructor
  · apply (div_le_div_iff₀ (by linarith : 0 < s) hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 3-s by linarith) (show 0 ≤ 1+s by linarith)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith

theorem etaMoment (a : ℝ) :
    6*s*(s^2-1)+4*(a*s-1)*(s^3+1)-3*a*(s^4-1) =
      (s+1)^2*(2*(s-2)+a*(s^2-2*s+3)) := by ring

#print axioms improvedChord
#print axioms gain
#print axioms eta
#print axioms etaMoment
#print axioms hourglass
#print axioms chord
#print axioms rescale
#print axioms negative
#print axioms positive
#print axioms collect
#print axioms sharp
#print axioms main
#print axioms low
#print axioms rectangle
#print axioms velocity
end Slide
