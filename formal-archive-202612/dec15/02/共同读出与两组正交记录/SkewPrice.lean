import Mathlib

namespace SkewPrice

theorem coord (a b : ℝ) :
    (a-b)^2 = 4*((a-b)/2)^2 ∧ ((a+b)/2)^2 - ((a-b)/2)^2 = a*b := by
  constructor <;> ring

theorem split (s c n r k : ℝ) (hs : 2 < s)
    (hc : (s-2)*(s^2-1)=16*s) :
    s*n-4*r-8/(s-1)*c+16/(s^2-1)*k =
      (s-2)*(n-c/2)+2*(n-2*r)-8/(s^2-1)*(c-2*k) := by
  have h1 : s-1 ≠ 0 := by linarith
  have h2 : s^2-1 ≠ 0 := by nlinarith
  field_simp
  linear_combination (c*(s-1))*hc

theorem budget (s k q r : ℝ) (hs : 2 < s) (hk : k ≤ 1) :
    2*s*(s+1)-4*q-r ≤ 2*s*(s+1)^2/(s+1-2*k) ↔
    0 ≤ (s+1-2*k)*(q+r/4)+s*(s+1)*k := by
  rw [le_div_iff₀ (show 0 < s+1-2*k by linarith)]
  constructor <;> intro h <;> linarith

theorem ellipse (m h d v k : ℝ) (hm : 1 < m) (hk : k ≤ (m-1)*(h-d)) :
    v+m/(m-1)*k ≤ (v+k+h)-d := by
  have ht : 0 < m-1 := by linarith
  field_simp
  linarith

theorem shift (m a u b l : ℝ) :
    a-2*l*b+l^2*u+l*((m-1)*(a-u)-(a+u-2*b)) =
      (1+(m-2)*l)/2*(2*a-u)+(1-(m+2)*l+2*l^2)/2*u := by ring

theorem four (z : ℝ) (hz : z^2=7) :
    let l := (3-z)/2
    1-(4+2)*l+2*l^2 = 0 ∧ (1+(4-2)*l)/2 = 2-z/2 := by
  dsimp
  constructor
  · linear_combination hz/2
  · ring

theorem sharp (m l : ℝ) (hm : 1 < m)
    (h : (l-1)*(2*m*(m-1)^2) ≤ 2*m*(m-1)) :
    l ≤ m/(m-1) := by
  rw [le_div_iff₀ (show 0 < m-1 by linarith)]
  by_contra! contra
  have hp : 0 < 2*m*(m-1) := by
    have : 0 < m := by linarith
    have : 0 < m-1 := by linarith
    positivity
  nlinarith [mul_pos hp (sub_pos.mpr contra)]

theorem margin (s z : ℝ) (hs : 5 < s) (hz : 5/2 < z) :
    1/4 < (s+1)/8-(4-z)/(s-2) := by
  rw [lt_sub_comm, div_lt_iff₀ (show 0 < s-2 by linarith)]
  nlinarith

theorem complete (h a b v : ℝ) (hh : 0 < h) :
    a - 2*b*v + h*v^2 = a - b^2/h + h*(v-b/h)^2 := by
  field_simp
  ring

#print axioms coord
#print axioms split
#print axioms budget
#print axioms ellipse
#print axioms shift
#print axioms four
#print axioms sharp
#print axioms margin
#print axioms complete
end SkewPrice
