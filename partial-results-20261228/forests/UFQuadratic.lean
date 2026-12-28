import Mathlib

/-! Algebra of the two-variable test. This module proves identities and an
implication for a table of numbers. It does not assert the remaining sign
hypothesis for graph tables. -/

namespace ForestStep

/-- Values of unnormalised counts, viewed in the ordered ring of integers.
The single-pair slots include larger connections. The three double-pair
slots u,v,w describe exactly two distinct connected components on the
labels. The slot z counts the all-together event. -/
structure Table where
  n : ℤ
  p : ℤ
  q : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  tc : ℤ
  td : ℤ
  ta : ℤ
  tb : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ

namespace Table
variable (m : Table)

def gap : ℤ := m.n * (m.u + m.v - m.w - m.z) + m.p * m.q

def sep : ℤ := m.n - m.p - m.q - m.a - m.b - m.c - m.d
  + 2 * (m.tc + m.td + m.ta + m.tb) + m.u + m.v + m.w - 3 * m.z

def quadMul (s t : ℤ × ℤ × ℤ) : ℤ := s.1*t.2.2 + s.2.1*t.2.1 + s.2.2*t.1

def second (x y : ℤ) : ℤ :=
  let F := (m.n, m.n*(x+y), (m.n-m.q)*x*y)
  let A := (m.n, (m.n-m.a)*x+(m.n-m.c)*y, (m.n-m.a-m.c-m.q+2*m.ta)*x*y)
  let B := (m.n, (m.n-m.b)*x+(m.n-m.d)*y, (m.n-m.b-m.d-m.q+2*m.tb)*x*y)
  let L := (m.n-m.p, (m.n-m.p-m.a-m.b+2*m.tc)*x + (m.n-m.p-m.c-m.d+2*m.td)*y,
    m.sep*x*y)
  let U := (m.p, (m.p-m.tc)*x+(m.p-m.td)*y, (m.p-m.tc-m.td+m.z-m.w)*x*y)
  m.p * (quadMul A B - quadMul F L) - m.n * quadMul U U

theorem second_identity (x y : ℤ) :
    m.second x y =
    m.p * (m.a*m.b*x^2 + (m.a*m.d+m.b*m.c-m.gap)*x*y + m.c*m.d*y^2) -
    m.n*(m.tc*x+m.td*y)^2 := by
  simp only [second,quadMul,sep,gap]
  ring

theorem quadratic_bound (a b c d D : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ x y : ℤ, 0 ≤ a*b*x^2 + (a*d+b*c-D)*x*y + c*d*y^2) : 0 ≤ D := by
  by_contra! hn
  let r := a*d + b*c - D
  have hr : 0 < r := sub_pos.mpr (lt_of_lt_of_le hn (add_nonneg (mul_nonneg ha hd)
    (mul_nonneg hb hc)))
  have hs : 4*(a*b)*(c*d) < r^2 := by
    have ht : a*d + b*c < r := by unfold r; omega
    have ht' : 0 ≤ a*d + b*c := add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)
    nlinarith only [sq_nonneg (a*d-b*c), mul_pos (sub_pos.mpr ht) (add_pos_of_pos_of_nonneg hr ht')]
  by_cases he : a*b = 0
  · have H := h (-(c*d+1)) 1
    change 0 ≤ a*b*(-(c*d+1))^2 + r*(-(c*d+1))*1 + c*d*1^2 at H
    have h1 : 1 ≤ r := by omega
    rw [he] at H
    nlinarith only [H, mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hd), h1]
  · have hab : 0 < a*b := lt_of_le_of_ne (mul_nonneg ha hb) (Ne.symm he)
    have H := h (-r) (2*(a*b))
    change 0 ≤ a*b*(-r)^2 + r*(-r)*(2*(a*b)) + c*d*(2*(a*b))^2 at H
    nlinarith only [H, mul_lt_mul_of_pos_left hs hab]

theorem sign_of_second (hn : 0 ≤ m.n) (hp : 0 < m.p)
    (ha : 0 ≤ m.a) (hb : 0 ≤ m.b) (hc : 0 ≤ m.c) (hd : 0 ≤ m.d)
    (h : ∀ x y : ℤ, 0 ≤ m.second x y) : 0 ≤ m.gap := by
  apply quadratic_bound m.a m.b m.c m.d m.gap ha hb hc hd
  intro x y
  have hs := h x y
  rw [m.second_identity] at hs
  exact nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg hn (sq_nonneg _)) (sub_nonneg.mp hs)) hp

theorem sign_when_disconnected (hn : 0 ≤ m.n) (hp : m.p = 0)
    (hu : 0 ≤ m.u) (hv : 0 ≤ m.v) (hs : m.w + m.z ≤ m.p) : 0 ≤ m.gap := by
  unfold gap
  rw [hp,zero_mul,add_zero]
  exact mul_nonneg hn (by omega)

end Table
end ForestStep
