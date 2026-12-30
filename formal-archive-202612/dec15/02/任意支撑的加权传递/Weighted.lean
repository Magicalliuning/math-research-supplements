import Mathlib
namespace JointLeakage

/-- Exterior-exterior term and two marginal residuals share the same budget. -/
theorem share (x y z t k : ℝ)
    (hx : x^2 + z^2 ≤ k) (hy : y^2 + z^2 ≤ k)
    (ht : 0 ≤ t) (hb : t ≤ 2*z + (x+y)/2) : t^2 ≤ 5*k := by
  have h : t^2 ≤ (2*z+(x+y)/2)^2 := by
    exact pow_le_pow_left₀ ht hb 2
  have e : (2*z+(x+y)/2)^2 ≤ 5*(z^2+(x^2+y^2)/2) := by
    nlinarith only [sq_nonneg (z-x-y), sq_nonneg (x-y)]
  linarith

theorem loss (u v t : ℝ) (hu : 0 ≤ u)
    (hv : (u+4)^2 * v^2 ≤ 5*(u+1)*t) : 12/5 * v^2 ≤ t := by
  have h : 0 < u+1 := by linarith
  apply le_of_mul_le_mul_left _ h
  nlinarith only [hv, mul_nonneg (sq_nonneg (u-2)) (sq_nonneg v)]

theorem truncation {E : Type*} [SeminormedAddCommGroup E] (x y : E) (a b : ℝ)
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) : ‖x-y‖ ≤ a+b :=
  (norm_sub_le x y).trans (add_le_add ha hb)

theorem tail_gain (w t s l g a b k : ℝ)
    (hs : 1 ≤ s)
    (hg : g ≤ l^2 - 4*w^2 + 8*a*w - 2*(s+2)*t^2 + 8*w*t)
    (hl : l^2 ≤ 4*a^2+16*b^2) (hk : a^2 + b^2 ≤ k) : g ≤ 16*k := by
  nlinarith only [hg,hl,hk,mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t),
    sq_nonneg (3*t-2*w), sq_nonneg (w-3*a)]

theorem tail_bound (u h g v ε x : ℝ)
    (hh : 0 < h) (hs : h/32*u ≤ g/h + ε)
    (hg : g ≤ 16*(x+1)*ε) (hv : v ≤ u) :
    v ≤ (512*(x+1)/h^2 + 32/h)*ε := by
  have hl : h^2*u ≤ 32*g + 32*ε*h := by
    field_simp at hs
    linarith
  apply hv.trans
  field_simp
  linarith

#print axioms share
#print axioms loss
#print axioms truncation
#print axioms tail_bound
#print axioms tail_gain
end JointLeakage
