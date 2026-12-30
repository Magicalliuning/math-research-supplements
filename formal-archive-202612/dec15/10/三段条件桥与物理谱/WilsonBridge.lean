import Mathlib

namespace WilsonBridge

/-- x, y and z are squared norms of u, Pj u and Pi Pj u. -/
theorem angle_loss {x y z r e : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hle : y ≤ x) (hcs : y^2 ≤ x*z) (h : y ≤ r^2*x+e) :
    y-z ≤ r^2*(x-y)+e := by
  rcases eq_or_lt_of_le (hy.trans hle) with hx|hx
  · subst x
    have : y = 0 := by linarith
    subst y
    linarith
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [hcs, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hle),
    mul_nonneg hy he]

/-- Loss in the norm when the scalar gradient inequality has error e. -/
theorem gradient {s a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (h : s*s ≤ a*s + b*s + e^2) : s ≤ a+b+e := by
  by_contra! hf
  have hs' : e < s := by linarith
  nlinarith [mul_lt_mul_of_pos_right hf (lt_of_le_of_lt he hs'),
    mul_le_mul_of_nonneg_right hs'.le he]

/-- Centers for two projected components of a joint conditional residual. -/
theorem pair_form {x S c r : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ S)
    (hr : 0 ≤ r) (hse : S ≤ 2*x) (hcs : S^2 ≤ x*(S+2*c))
    (ha : 2*c ≤ r*S) (hl : -(r*S) ≤ 2*c) :
    -r*(2*x-S) ≤ 2*(x-S+c) := by
  rcases eq_or_lt_of_le hx with h|h
  · subst x
    have : S = 0 := by linarith
    subst S
    linarith
  have hm : S ≤ (1+r)*x := by
    by_contra! hh
    have hp : 0 < S := by
      have : 0 < (1+r)*x := by positivity
      linarith
    nlinarith only [mul_lt_mul_of_pos_left hh hp, hcs,
       mul_le_mul_of_nonneg_left ha hx]
  apply le_of_mul_le_mul_left _ h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hse) (sub_nonneg.mpr hm), hcs]

theorem neighbor_square (r a b : ℝ) :
    (r*(a+b))^2 ≤ 2*r^2*(a^2+b^2) := by
  nlinarith [sq_nonneg (r*(a-b))]

theorem energy_transfer {r x : ℝ} (h : (1-2*r)*(1+x^2) ≤ (1-x)^2) :
    x ≤ r*(1+x^2) := by linarith

theorem chebyshev_argument {r : ℝ} (h : 0 < r) :
    2/(2*r)^2-1 = 2*(1/(2*r))^2-1 := by
  field_simp

#print axioms angle_loss
#print axioms gradient
#print axioms pair_form
#print axioms neighbor_square
#print axioms energy_transfer
#print axioms chebyshev_argument
end WilsonBridge
