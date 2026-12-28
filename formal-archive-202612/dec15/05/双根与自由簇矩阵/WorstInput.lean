import Mathlib
namespace WorstInput

theorem linear (m u : ℝ) :
    (2*m-u)*(1-m)=m*(1-u)+(1-2*m)*(m-u) := by ring

theorem transverse (a b x y G k r t j : ℝ) :
    let v := a+r*x
    let w := b+t*y
    let s := v^2+w^2+2*(1+2*k)*(a-x)*(b-y)-4*k*j
    (G-r*x-t*y)^2-s =
       (G^2-(a+b)^2-4*k*a*b)+
       2*(x*((1+2*k)*b-r*(a+G))+y*((1+2*k)*a-t*(b+G))
          -(1+2*k-r*t)*x*y+2*k*j) := by
  dsimp
  ring

theorem bracket (a b k G r : ℝ) (hr : (1+a)*r=1-a) :
    (1+2*k)*b-r*(a+G) =
      2*a*(a+b-1)/(1+a)+2*k*b-r*(G-a-b) := by
  have ha : 1+a ≠ 0 := by
    intro bad
    rw [bad,zero_mul] at hr
    linarith
  field_simp
  linear_combination -(2*a+b)*hr

theorem cap (a b k G r : ℝ)
    (ha : 0 ≤ a) (hs : 1 ≤ a+b)
    (hg : a+b ≤ G) (he : G^2=(a+b)^2+4*k*a*b) (hr : (1+a)*r=1-a) :
    2*a*(a+b-1)/(1+a)+2*k*b^2/(a+b) ≤ (1+2*k)*b-r*(a+G) := by
  rw [bracket a b k G r hr]
  have hr1 : r ≤ 1 := by nlinarith
  have h0 := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.mpr hg)
  have h1 : (G-a-b)*(a+b) ≤ 2*k*a*b := by
    nlinarith [sq_nonneg (G-a-b)]
  have h2 : 0 < a+b := by linarith
  have h3 : r*(G-a-b)*(a+b) ≤ 2*k*a*b := by
    linarith only [h1,mul_le_mul_of_nonneg_right h0 h2.le]
  linarith only [(div_le_iff₀ h2).mpr
    (show 2*k*b^2 ≤ (2*k*b-r*(G-a-b))*(a+b) by linarith)]

theorem sumcap (a b x y k : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ a+b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ a) (hy' : y ≤ b)
    (hxk : 4*x ≤ k*(a-x)*(1+a)) (hyk : 4*y ≤ k*(b-y)*(1+b)) :
    (2*k+2*(a+b)/((1+a)*(1+b)))*x*y ≤
       x*(2*a*(a+b-1)/(1+a)+2*k*b^2/(a+b))+
       y*(2*b*(a+b-1)/(1+b)+2*k*a^2/(a+b)) := by
  have h0 : 0 ≤ a+b-1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2*a*(a+b-1)*x*(a+b) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hx' (show 0 ≤ 2*b*(a+b-1)*y*(a+b) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hxk (show 0 ≤ 2*a*y*(1+b) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hyk (show 0 ≤ 2*b*x*(1+a) by positivity)
  have h5 := mul_nonneg (show 0 ≤ 2*(a+b)*x*y by positivity) (sq_nonneg (a+b-1))
  field_simp
  nlinarith only [h1,h2,h3,h4,h5,
    show 0 ≤ 2*a*(a+b-1)*x*(a+b) by positivity,
    show 0 ≤ 2*b*(a+b-1)*y*(a+b) by positivity,
    show 0 ≤ 16*a*b*x*y by positivity,
    show 0 ≤ 6*(a+b)*x*y by positivity]

theorem slack (s k u a x : ℝ)
    (hu : 0 ≤ u) (hk : k=s^2-1)
    (ha : 0 ≤ a) (hc : 2*x ≤ (s-1)*u*(1+a)) :
    4*x ≤ k*u*(1+a) := by
  rw [hk]
  nlinarith [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ u*(1+a) by positivity)]

theorem pure (F s h q a b : ℝ) (hg : h*F^2=h*s^2+4*q*a*b) :
    ((F-s)/2)*(h*(F+s)/2)=q*a*b := by linarith

#print axioms linear
#print axioms transverse
#print axioms bracket
#print axioms cap
#print axioms sumcap
#print axioms slack
#print axioms pure
end WorstInput
