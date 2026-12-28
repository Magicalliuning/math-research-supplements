import Mathlib

namespace SeparatedKernel

theorem alongInput (f g u v z e s : ℝ) :
    (f*(u+z)+g*v-s)*(u+v-s+e)-(f*u+g*v-s)*(u+z+v-s+e)
      = z*(v*(f-g)+e*f-s*(f-1)) := by ring

theorem againstInput (f g u v z e s : ℝ) :
    (f*u+g*(v+z)-s)*(u+v-s+e)-(f*u+g*v-s)*(u+v+z-s+e)
      = z*(-u*(f-g)+e*g+s*(1-g)) := by ring

theorem neutral (c f g u v s e E : ℝ) (hc : e ≤ c*(f-1)) (he : 0 ≤ E) :
    c*(f*u+g*v-s+E)+e*E ≤ c*(f*(u+E)+g*v-s) := by
  nlinarith only [mul_le_mul_of_nonneg_right hc he]

theorem productI (a b l m j k e d s : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hx : e+s*j ≤ a*l) (hy : d+s*k ≤ b*m) :
    e+d+e*d+s*(j+k+j*k) ≤ a*b*(l+m+l*m) := by
  have hs0 : 0 ≤ s := by linarith
  have hl : 0 ≤ e+s*j := by positivity
  have hm : 0 ≤ d+s*k := by positivity
  have h1 := mul_le_mul_of_nonneg_right hb (hl.trans hx)
  have h2 := mul_le_mul_of_nonneg_right ha (hm.trans hy)
  have h3 := mul_le_mul hx hy hm (hl.trans hx)
  have h4 := mul_le_mul_of_nonneg_right hs (show 0 ≤ s*j*k by positivity)
  linarith only [h1,h2,h3,h4,hx,hy,show 0 ≤ e*s*k by positivity,
    show 0 ≤ d*s*j by positivity]

theorem productII (a b m n e d r t w y s : ℝ)
    (hb : 1 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (har : t ≤ a*r)
    (hx : s*w ≤ a*m+e) (hy : s*y ≤ b*n+d) :
    s*(w+t*y) ≤ a*b*(m+r*n)+e+d+e*d := by
  have hb0 : 0 ≤ b := by linarith
  linarith only [hx,mul_le_mul_of_nonneg_left hy ht,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ a*m by positivity),
    mul_le_mul_of_nonneg_right har (show 0 ≤ b*n by positivity),
    mul_le_mul_of_nonneg_right ht1 hd,mul_nonneg he hd]

theorem wire (q p y l j : ℝ) :
    (y-(1-q)*l+j)*(1-p)-(y-l)*(1-(1-q)*p) =
      q*(l-p*y)+(1-p)*j := by ring

#print axioms alongInput
#print axioms againstInput
#print axioms neutral
#print axioms productI
#print axioms productII
#print axioms wire
end SeparatedKernel
