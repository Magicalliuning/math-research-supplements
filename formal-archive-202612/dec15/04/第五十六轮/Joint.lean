import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Joint56

theorem radius (p : ℝ) (hp : 0 < p) (h : p ≤ 49/625) : 13 - 1/p ≤ 12/49 := by
  have a : 625/49 ≤ 1/p := by
    apply (le_div_iff₀ hp).mpr
    linarith
  linarith

theorem trace_test (x y a r : ℝ) (h : 0 ≤ x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hr : r ≤ 12/49) (hc : y^2 ≤ r*a) : 49*x^2 ≤ 12*a := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith),
    mul_nonneg (sub_nonneg.mpr hr) ha]

theorem one (s : ℝ) (h : 49*(s-3)^2 ≤ 12*(s+3)) : s < 87/20 := by
  by_contra! h'
  nlinarith [sq_nonneg (s-87/20)]

theorem two_constant (s : ℝ) :
    s + (13/8)^2*3 + (3/40)^2*13 - 2*(3/40)*(s-13/8*3)
       = 17/20*s+6981/800 := by ring

theorem two (s : ℝ) (h : 49*(s-117/20)^2 ≤ 12*(17/20*s+6981/800)) :
    s < 39/5 := by
  by_contra! h'
  nlinarith [sq_nonneg (s-39/5)]

theorem three (x : ℝ) (h : 49*x^2 ≤ 12*(21-(6-x)^2/12+15)) :
    9+x < 597/50 := by
  by_contra! h'
  nlinarith [sq_nonneg (x-147/50)]

theorem cross (a b t : ℝ) (ha : a ≤ 8+8/5) (hb : b ≤ 6+6/5)
    (ht : 1/4 ≤ t) (h : 49*2^2 ≤ 12*(a+b-2*t)) : False := by linarith

theorem positive_intersection (a b : ℕ) (ha : a = 8) (hb : b = 6)
    (r u : ℕ) (hu : u ≤ 13) (h : a+b = r+u) : r ≥ 1 := by omega

#print axioms radius
#print axioms trace_test
#print axioms one
#print axioms two_constant
#print axioms two
#print axioms three
#print axioms cross
#print axioms positive_intersection
end Joint56
