import Mathlib

namespace JointRows

theorem regroup (x a ξ u l k mu r c : ℝ) (hp : 0 < mu)
    (col : 4*a = u+c) (err : r = 2*x - 2*mu*c + 2*mu^2*a) :
    x/mu - (2*a-ξ/2-l/4) =
      r/(2*mu)+(ξ-2*u+(4-2*k)*a)/2+l/4+(k-mu)*a := by
  field_simp
  nlinarith

theorem cauchy3 (e r l b u : ℝ) (hp : 0 < u) :
    (e + b*r/u + l)^2 ≤ (6+2*b^2/u)*(e^2/2+r^2/(2*u)+l^2/4) := by
  have w : 0 ≤ (2*e-l)^2/2 + (r-b*e)^2/u + (2*r-b*l)^2/(2*u) := by
    positivity
  apply sub_nonneg.mp
  convert w using 1
  field_simp
  ring

theorem charge (t u b : ℝ) (ht : 384/1000 ≤ t) (ht' : t ≤ 385/1000)
    (hu : 73/100 ≤ u) (hu' : u ≤ 735/1000)
    (hb : b^2 = 2*(1+t)^2) :
    6+2*b^2/u < 17 ∧ (143/100)^2 < (1+t)^2+t^2 ∧
     -(2/100) < 5/4-t-t^2-u ∧ 2*u+80*u^2 < 46 := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')
  have v := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
  constructor
  · have up : 0 < u := by linarith
    field_simp
    nlinarith
  constructor
  · nlinarith [sq_nonneg (t-384/1000)]
  constructor <;> nlinarith

theorem joint (e q a b L z : ℝ) (he : e^2/2 ≤ L) (hq : q^2/2 ≤ L)
    (ha : 143/100 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 71/100)
    (hp : 0 ≤ q) (hc : z ≤ 17*L)
    (hm : max (a-e) 0 ^ 2 ≤ (b+q)^2 + z) :
    1/40 ≤ L := by
  by_contra! h
  have h1 : e < 225/1000 := by nlinarith
  have h2 : q < 225/1000 := by nlinarith
  have h3 : 1205/1000 ≤ max (a-e) 0 := by
    exact le_trans (by linarith) (le_max_left _ _)
  nlinarith [sq_nonneg (max (a-e) 0 - 1205/1000),
    mul_nonneg (show 0 ≤ 935/1000-(b+q) by linarith) (show 0 ≤ 935/1000+b+q by linarith)]

theorem net (d k u m L x y : ℝ) (hd : 19/10 ≤ d) (hk : -(2/100) ≤ k-u)
    (hm : 0 ≤ m) (hL : m/40 ≤ L) (hx : x ≤ 46*L)
    (hy : L+(k-u)*m ≤ y) : x/125 ≤ d*y := by
  have h : L/5 ≤ y := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hm]
  have h' : 0 ≤ y := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) h']

#print axioms regroup
#print axioms cauchy3
#print axioms charge
#print axioms joint
#print axioms net
end JointRows
