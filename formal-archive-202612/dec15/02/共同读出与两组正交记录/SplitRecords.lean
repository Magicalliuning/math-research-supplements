import Mathlib
namespace SplitRecords

theorem coef (s t d : ℝ) (h : s^3-2*s^2-17*s+2=0)
    (ht : s*t=2) (hd : (s-1)*d=8) :
    s = 1+t+2*d ∧ 2*t*d = 2-t-t^2 := by
  have hs : s ≠ 0 := by intro h0; rw [h0] at ht; norm_num at ht
  have hs' : s-1 ≠ 0 := by intro h1; rw [h1] at hd; norm_num at hd
  have he : s = 1+t+2*d := by
    apply mul_left_cancel₀ (mul_ne_zero hs hs')
    linear_combination h - (s-1)*ht - 2*s*hd
  exact ⟨he, by linear_combination ht - t*he⟩

theorem decomp (s t d g N r u δ Δ : ℝ) (ht : s*t=2)
    (hd : 2*t*d=2-t-t^2) :
    t/2*(s*N-4*r-d/2*(g+2*u)+δ/2*Δ) =
    N-(1-t^2)*g/2-2*t*r+t*(1-t)*u/2+
    t*(d+(1-t))/4*(g-2*u)+t*δ/4*Δ := by
  linear_combination N/2*ht - g/4*hd

theorem transverse (t r a b u : ℝ) :
    -2*t*r+t*(1-t)*u =
    -2*(r-(1-t)*a+(1-t)^2*b)+2*(1-t)*(r-a+b)+t*(1-t)*(u-2*b) := by
  ring

theorem split (t i j x y : ℝ) (hi : i^2=i) (hj : j^2=j) :
    (1-(1-t^2)*i)*x^2+(1-(1-t^2)*j)*y^2-2*t*(1-(1-t)*i*j)*x*y =
    ((1-(1-t)*i)*x-(1-(1-t)*j)*y)^2+2*(1-t)*(1-i)*(1-j)*x*y := by
  linear_combination -(1-t)^2*x^2*hi - (1-t)^2*y^2*hj

theorem zerozero (t x y : ℝ) (ht : 0 ≤ t) (hT : t ≤ 1) :
    0 ≤ x^2+y^2-2*t*x*y := by
  linarith [mul_nonneg ht (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg y)]

theorem equality (s t d : ℝ) (ht : s*t=2) (he : s=1+t+2*d) :
    4*(1+2*t)+8*d=2*s*(2+t^2) ∧
    2*(2+t^2)-(1-t^2)*4-2*t*(1+2*t-(1-t))=0 := by
  exact ⟨by linear_combination -4*he - 2*t*ht, by ring⟩

#print axioms coef
#print axioms decomp
#print axioms transverse
#print axioms split
#print axioms zerozero
#print axioms equality
end SplitRecords
