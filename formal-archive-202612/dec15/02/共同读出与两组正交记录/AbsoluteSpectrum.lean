import Mathlib
namespace AbsoluteSpectrum

theorem account (s t d n e g S R B Q z l : ℝ) (hs : s=1+t+2*d)
    (hg : g=n-e) (hS : 2*l=g+S-8*Q) (hR : z=n-2*R-4*B) :
    s*n-4*R-d*(2*g-S) =
    (s-2)*e+2*z-2*(1-t)*l+(d+1-t)*S+8*(B-(1-t)*Q) := by
  linear_combination (n-e)*hs + (1-t-2*d)*hg + (1-t)*hS - 2*hR

theorem diagonal (s t x a b : ℝ) (ht : t*s=2) :
    (s-2)*(a^2+b^2)+2*x^2-2*(1-t)*(x-a+b)^2 =
    s*(t*x+(1-t)*(a-b))^2+2*(s-2)*a*b := by
  linear_combination (-t*x^2-2*(1-t)*x*(a-b)+(2-t)*(a-b)^2)*ht

theorem transverse (s t a b : ℝ) (ht : t*s=2) :
    (s-2)*(a^2+b^2)-2*(1-t)*(a-b)^2 =
    (s-4)*(1-t)*(a^2+b^2)+2*(1-t)*(a+b)^2 := by
  linear_combination (a^2+b^2)*ht

theorem cost (s t x a b : ℝ) (hs : 4 < s) (ht : t*s=2)
    (hg : 0 ≤ a*b) :
    0 ≤ (s-2)*(a^2+b^2)+2*x^2-2*(1-t)*(x-a+b)^2 := by
  rw [diagonal s t x a b ht, mul_assoc (2*(s-2)) a b]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (mul_nonneg (by linarith) hg)

theorem edge (t k o g : ℝ) (hk' : k ≤ 1) (ht : 0 < t) (hT : t < 1) :
    -((1-t)^2/(4*t))*(g-k*o)^2 ≤ o^2-(1-t)*o*g := by
  have ha : 0 ≤ (1-t)*(1-k)*o^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have he : 0 ≤ (2*t*o-(1-t)*(g-k*o))^2/(4*t) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have eq : o^2-(1-t)*o*g+(1-t)^2/(4*t)*(g-k*o)^2 =
      (2*t*o-(1-t)*(g-k*o))^2/(4*t)+(1-t)*(1-k)*o^2 := by
    field_simp
    ring
  linarith

#print axioms account
#print axioms diagonal
#print axioms transverse
#print axioms cost
#print axioms edge
end AbsoluteSpectrum
