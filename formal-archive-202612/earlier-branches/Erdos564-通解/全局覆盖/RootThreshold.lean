import Mathlib.Tactic

/-! Finite bounds for the rooted extension obstruction.
D is the edge count divided by the order w, u the number missing
from the overlap together with the root, and x a degree error bound. -/
namespace RootThreshold

theorem near (w D s u r x : ℝ)
    (hw : 1 ≤ w) (hs : 1 ≤ s) (hD : 4*w^2 ≤ 25*D)
    (hsq : 1000*s^2 ≤ w) (hx : 0 ≤ x) (herr : 100*s*x ≤ w^2)
    (hu : s ≤ u) (hU : u ≤ 4*s) (hr : r ≤ 2*s-1) :
    D*(r+u) + w^2/20 ≤ (3*D-x)*u-u^2*w/2 := by
  have h1 : u*x ≤ 4*(s*x) := by nlinarith
  have h2 : u^2 ≤ 16*s^2 := by nlinarith
  have h3 : 1000*u^2*w ≤ 16*w^2 := by
    have v : 1000*u^2 ≤ 16*w := by linarith
    nlinarith [mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ w)]
  have h4 : 0 ≤ D := by nlinarith
  have h5 : 1 ≤ 2*u-r := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h5 h4]

theorem midrange (w D s u r x : ℝ)
    (hw : 1 ≤ w) (hs : 1 ≤ s) (hD : 4*w^2 ≤ 25*D)
    (hx : 0 ≤ x) (herr : 100*s*x ≤ w^2)
    (hu : 4*s ≤ u) (hU : 10*u ≤ w) (hr : r ≤ 2*s-1) :
    D*(r+u) + w^2/20 ≤ (3*D-x)*u-u^2*w/2 := by
  have h0 : 0 ≤ u := by linarith
  have h1 : 100*x ≤ w^2 := by nlinarith
  have h2 : 10*u^2*w ≤ u*w^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hU (by nlinarith : 0 ≤ u*w)]
  have h3 : 0 ≤ D := by nlinarith
  have h4 : 1 + u ≤ 2*u-r := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 h3, mul_le_mul_of_nonneg_left hD h0,
    mul_le_mul_of_nonneg_right h1 h0, mul_nonneg h0 (sq_nonneg w)]

theorem far (w D v r : ℝ)
    (hw : 100 ≤ w) (hD : 4*w^2 ≤ 25*D)
    (hv : 0 ≤ v) (hV : 10*v ≤ 9*w)
    (hr : 0 ≤ r) (hR : 100*r ≤ w) :
    (v^2+r*v+r^2)/6 ≤ D-w/20 := by
  have h1 : 100*v^2 ≤ 81*w^2 := by nlinarith
  have h2 : 10000*r^2 ≤ w^2 := by nlinarith
  have h3 : 100*r*v ≤ w^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hR hv]
  nlinarith

theorem obstruction (w D s x e : ℝ)
    (hw : 0 ≤ w) (hj : w/2 ≤ w-3*s)
    (err : s*x+e ≤ w^2/400) :
    (w-3*s)*(D-w/100) - (w*D-s*(3*D+x)-e) ≤ -w^2/400 := by
  nlinarith [mul_le_mul_of_nonneg_right hj hw]

theorem endpoint (a j : ℝ) (hj : 3 ≤ j) (ha : j ≤ a) :
    j*(j-1)*(j-2)/6 ≤ (j-1)*(a*(a-2)/6) := by
  have h : j*(j-2) ≤ a*(a-2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ j-1)]

#print axioms near
#print axioms midrange
#print axioms far
#print axioms obstruction
#print axioms endpoint
end RootThreshold
