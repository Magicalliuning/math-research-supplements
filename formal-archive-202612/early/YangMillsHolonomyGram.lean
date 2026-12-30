import Mathlib

namespace YangMillsHolonomyGram

/-- If x is the larger squared length of the two imaginary quaternions
and h the squared perpendicular part of the shorter, det = x*h.
The minimum Gram eigenvalue is at least h/2. -/
theorem short_perpendicular {x y h lo hi : ℝ} (hx : 0<x) (hy : y≤x)
    (hl : 0≤lo) (tr : lo+hi=x+y) (det : lo*hi=x*h) :
    h/2 ≤ lo := by
  have e : hi ≤ 2*x := by linarith
  have b := mul_le_mul_of_nonneg_left e hl
  by_contra! bad
  nlinarith only [det,b,mul_pos hx (show 0<h-2*lo by linarith)]

/-- In an orthonormal frame with the longer colour along the first axis:
a²,b²+c² are the squared row lengths and c² is the transverse part. -/
theorem gram_determinant (a b c : ℝ) :
    a^2*(b^2+c^2)-(a*b)^2=a^2*c^2 := by ring

/-- Trace shift in the 2 by 2 Wishart cone density. -/
theorem wishart_shift (a b d x y z t : ℝ) :
    a*(x+t)+2*b*y+d*(z+t)=(a*x+2*b*y+d*z)+t*(a+d) := by ring

/-- Threshold and Neumann diameter enter additively in the block estimate. -/
theorem exclude_low {N E lam b pin : ℝ} (hn : 0<N) 
    (est : N≤(pin+b)*E) (budget : lam*(pin+b)<1) (hc : 0≤pin+b) :
    lam*N < E := by
  by_contra! h
  have e := mul_le_mul_of_nonneg_left h hc
  have d := mul_lt_mul_of_pos_right budget hn
  nlinarith only [est,e,d]

end YangMillsHolonomyGram
