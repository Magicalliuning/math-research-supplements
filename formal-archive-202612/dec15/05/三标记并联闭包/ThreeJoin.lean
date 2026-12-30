import Mathlib

namespace ThreeJoin

-- h = 1-q. The bilinear form is h times the polar form used in the note.
def sq (h a b : ℝ) := h*(a+b)^2 + 4*(1-h)*a*b
def polar (h a b c d : ℝ) := h*(a+b)*(c+d) + 2*(1-h)*(a*d+b*c)

theorem liu (h a b z : ℝ) :
    sq h a b - h*(2*(a+b+(1-h)*z)-(a+b))^2 =
    4*(1-h)*((a-h*z)*(b-h*z)-h*z^2) := by unfold sq; ring

theorem gram (h a b c d : ℝ) :
    (polar h a b c d)^2 - sq h a b * sq h c d =
      4*(1-h)*(a*d-b*c)^2 := by unfold sq polar; ring

theorem mixed (h a b c d p r : ℝ)
    (hh : 0 < h) (hl : h ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : h*p^2 ≤ sq h a b) (hr : h*r^2 ≤ sq h c d) :
    h*p*r ≤ polar h a b c d := by
  have hq : 0 ≤ 1-h := by linarith
  have hy : 0 ≤ sq h a b := le_trans (by positivity) hp
  have hz : 0 ≤ polar h a b c d := by unfold polar; positivity
  have hmul := mul_le_mul hp hr (by positivity) hy
  have hk : (h*p*r)^2 ≤ (polar h a b c d)^2 := by
    linarith only [hmul, gram h a b c d,
      show 0 ≤ 4*(1-h)*(a*d-b*c)^2 by positivity]
  by_contra! hbad
  nlinarith only [hk, hz, hbad]

theorem defect (h u v m n j : ℝ) :
    h*u*v+2*(1-h)*j-h*(2*m-u)*(2*n-v) =
     2*((h*u*v+(1-h)*j-h*m*n) - h*(m-u)*(n-v)) := by ring

theorem sumSquare (h a b c d p r x y : ℝ) :
    sq h (x*a+y*c) (x*b+y*d) - h*(x*p+y*r)^2 =
      x^2*(sq h a b-h*p^2)+y^2*(sq h c d-h*r^2)
       + 2*x*y*(polar h a b c d-h*p*r) := by unfold sq polar; ring

-- W is the vector before the positive coordinatewise product is added.
-- F = sqrt(sq(W)/h), T = x*p+y*r, L = Z-h*K.
theorem gain (h F T x y L D : ℝ)
    (hd : 0 < D) (ht : T ≤ F) (hcap : h*(F+T) ≤ 2*D)
    (hgap : 4*x*y*L ≤ h*(F^2-T^2)) :
    x*y*L/D ≤ (F-T)/2 := by
  rw [div_le_iff₀ hd]
  have hk := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr ht)
  linarith only [hgap, hk]

theorem charge (h M m n u v Z D : ℝ)
    (hh : 0 ≤ h) (hd : 0 < D) (hM : 0 ≤ M)
    (hh1 : h ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (hu : u ≤ m) (hv : v ≤ n)
    (heq : D*(1-M) = (1-m)*(1-n))
    (hs : 0 ≤ Z-h*(m-u)*(n-v)) :
    Z*(1-M) ≤ (m-u)*(n-v) +
      (1-u)*(1-v)*(Z-h*(m-u)*(n-v))/D := by
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left hu 1) (sub_le_sub_left hv 1)
      (sub_nonneg.mpr hn) (sub_nonneg.mpr (hu.trans hm))) hs
  rw [← heq] at ha
  have hb := (le_div_iff₀ hd).mpr
    (show (1-M)*(Z-h*(m-u)*(n-v))*D ≤
      (1-u)*(1-v)*(Z-h*(m-u)*(n-v)) by linarith only [ha])
  have hc : 0 ≤ 1-h*(1-M) := by nlinarith
  have he := mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
  linarith only [hb, he]

theorem cancel (h u v m n j M : ℝ)
    (heq : (1-h*m*n)*M = m+n-(1+h)*m*n) :
    (1-v)*m+(1-u)*n+(1-h)*(u*v-j) -
    (1-(h*u*v+(1-h)*j))*M =
    (m-u)*(n-v)-(h*u*v+(1-h)*j-h*m*n)*(1-M) := by
  linarith only [heq]

#print axioms liu
#print axioms gram
#print axioms mixed
#print axioms defect
#print axioms sumSquare
#print axioms gain
#print axioms charge
#print axioms cancel
end ThreeJoin
