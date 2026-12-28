import Mathlib
namespace ChannelGap

theorem polar (a h x y z : ℝ) (hh : h = a-2*x+y) (hz : z=x-y) :
    a-x=h+z := by linarith

theorem blocks (a b : ℝ) :
    (3:ℝ)/4*(a+b)^2+1/4*(a-b)^2=a^2+b^2+a*b := by ring

theorem pricing :
    let x : ℝ := 160
    let y : ℝ := 1200/13
    let p : ℝ := 117200/507
    let q : ℝ := 10720/507
    108/x+30/y=1 ∧ 30/x+75/y=1 ∧ 108*p+30*q=x^2 ∧ 30*p+75*q=y^2 ∧
    p+q=x+y ∧ x+y=3280/13 ∧ p>q ∧ q>21 ∧ x+y<256 ∧ 90<y ∧ y<x ∧
    1/y-1/x=11/2400 := by
  norm_num

theorem coercive (p q r : ℝ) :
    (108*p+30*q)*p+(30*p+75*q)*q+2*(90+30)*r^2 ≥
      45*(p^2+q^2+2*r^2) := by
  nlinarith [sq_nonneg (p+q),sq_nonneg p,sq_nonneg r]

theorem radius (p q r : ℝ) (hp : 21 < p) (hq : 45*q ≤ 2*160*16*r)
    (hr : r ≤ 1/20) : 15 < p-q := by linarith

theorem witness (gap a b c : ℝ)
    (ha : a ≤ 1/20) (hb : b ≤ 1/20) (hc : 7 ≤ c)
    (he : 15*(11/2400)*c ≤ gap+2*(a+b)) :
    1/4 < gap := by linarith

theorem penalty (d δ tx ty e g : ℝ)
    (hd : 19/10 ≤ d) (hl : 3/10 ≤ δ)
    (hx : 0 ≤ e-tx) (hy : 0 ≤ e-ty) (hg : 0 ≤ g)
    (hc : 1/400 ≤ (e-tx)+(e-ty) ∨ 1/16 ≤ g) :
    d/2*(tx+ty)-δ/2*g ≤ d*e-1/500 := by
  rcases hc with h | h
  · nlinarith [mul_nonneg (by linarith : 0 ≤ δ) hg,
      mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ d)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ d) hx,
      mul_nonneg (by linarith : 0 ≤ d) hy,
      mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ δ)]

#print axioms polar
#print axioms blocks
#print axioms pricing
#print axioms coercive
#print axioms radius
#print axioms witness
#print axioms penalty
end ChannelGap
