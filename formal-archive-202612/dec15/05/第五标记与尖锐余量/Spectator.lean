import Mathlib

namespace Spectator

theorem graft (s t x y r : ℝ) :
    (x+t*r)*(y+s*r)-(1+s*x+t*y+s*t*r)*r=x*y-r := by
  ring

theorem correction (x y r K : ℝ) :
    x*y-r=K-((K+r)-x*y) := by ring

theorem triangle (a b c q s t : ℝ) :
    (1+b+t+c)*(1+a+s+c) -
      ((1+a+s)*(1+b+t)+c*(1+a+b+s+t+q*a*b)) =
    c*(1+c-q*a*b) := by ring

theorem gap (m c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hm : 3+c < m) (hb : 2*(1+c) < q*m^2) :
    c*(1+c-q*m*m) < -(q*c/8)*(3+m+c)^2 := by
  have h1 : (3+m+c)^2 < 4*m^2 := by
    nlinarith [mul_pos (show 0 < m-(3+c) by linarith) (show 0 < 3*m+3+c by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hb hc,
    mul_lt_mul_of_pos_left h1 (mul_pos hq hc)]

theorem rayleigh (p s j l h : ℝ) :
    (1-h*p)*(1-h*s)-(1-h*(p+s+j)+h^2*l) =
    h*(j-h*(l-p*s)) := by ring

theorem sharpStep (h p d k : ℝ) (hh : 0 < h) (hle : h < 1)
    (hp : p ≤ 1) (hd : 0 ≤ d) (hk : 0 < k) :
    (d * ((1-h/2)/8) / (1-h*p/4)^2) / (k*(1/8)/(1-h*p/4))
      ≤ d/k * ((1-h/2)/(1-h/4)) := by
  have he : 1-h/4 ≤ 1-h*p/4 := by nlinarith
  have hi : 0 < 1-h/4 := by linarith
  have hz := lt_of_lt_of_le hi he
  have hq : 0 < 1-h/2 := by linarith
  calc
    _ = d/k * ((1-h/2)/(1-h*p/4)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hq.le hi he) (div_nonneg hd hk.le)

#print axioms graft
#print axioms correction
#print axioms triangle
#print axioms gap
#print axioms rayleigh
#print axioms sharpStep
end Spectator
