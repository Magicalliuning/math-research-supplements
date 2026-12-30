import Mathlib
namespace TwoRootOrder

theorem separated (q a b c d : ℝ) :
    (q+a+b)*(q+c+d)-(q+a+c+a*c+b+d+b*d) =
      (a-(1-q))*(d-(1-q))+(b-(1-q))*(c-(1-q))-(1-q)*(2-q) := by ring

theorem wired (q u v : ℝ) :
    (q+u+v+u*v)-(q+u)*(q+v) = (1-q)*(q+u+v) := by ring

theorem lift (a b c d u v z w h : ℝ) (ha : h ≤ a) (hb : h ≤ b)
    (hc : h ≤ c) (hd : h ≤ d) (hu : a ≤ u) (hv : b ≤ v)
    (hz : c ≤ z) (hw : d ≤ w) :
    (a-h)*(d-h)+(b-h)*(c-h) ≤ (u-h)*(w-h)+(v-h)*(z-h) := by
  exact add_le_add
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

theorem merged (q x y z : ℝ) (h : x+y ≤ z) (hq : 0 < q) :
    (x+y)*(q+z) ≤ z*(q+x+y) := by nlinarith [mul_le_mul_of_nonneg_left h hq.le]

theorem mixture (p m v j q : ℝ) :
    (1-p)*(q*m+v+j)-(1-(1-q)*p)*(v+j) =
      q*(m-p*(m+v)-p*j) := by ring

theorem complete (q a b : ℝ) :
    q*((1+a)*(1+b))-(q+a+b)=q*a*b-(1-q)*(a+b) := by ring

#print axioms separated
#print axioms wired
#print axioms lift
#print axioms merged
#print axioms mixture
#print axioms complete
end TwoRootOrder
