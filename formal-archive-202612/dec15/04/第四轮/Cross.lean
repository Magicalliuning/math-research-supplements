import Mathlib
namespace Lift04
open Finset
set_option maxHeartbeats 650000

/-- If three row masses have pairwise products in the prime subfield,
    all of them are 1. -/
theorem unit_mass {k : Type*} [Field k] [CharP k 2] {a b c : k}
    (h : a*b = 1) (g : a*c = 1) (r : b*c = 1) : a = 1 := by
  have hs : a^2 = 1 := by
    calc
      _ = (a*b)*(a*c) := by rw [show a*b*(a*c) = a^2*(b*c) by ring,r,mul_one]
      _ = 1 := by rw [h,g,mul_one]
  have he : (a-1)^2 = 0 := by
    rw [sub_sq,hs,show (2:k) = 0 by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]]
    simp [CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

/-- The support lower bound from the five Fourier minors and
    Cauchy-Davenport, away from two full supports. -/
theorem non_full (k l m : ℝ) (hk : 1 ≤ k) (hl : k ≤ l) (hu : l ≤ 5)
    (h2 : 2 ≤ l) (hn : k ≤ 4) (hm : min 5 (k+l-1) ≤ m) :
    10 ≤ 6*m-k*l := by
  by_cases ht : 5 ≤ k+l-1
  · rw [min_eq_left ht] at hm
    nlinarith [mul_le_mul hn hu (by linarith : 0 ≤ l) (by norm_num)]
  · rw [min_eq_right (le_of_not_ge ht)] at hm
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 6-l by linarith)]

theorem two_singletons (s t : ℕ) (hn : s ≤ 5) (ht : t ≤ 8)
    (hg : s+2*(5-s) ≤ t) : 2 ≤ s := by omega

theorem one_edge (i j k : ℕ) (h : i+j+k=25)
    (hi : i=5 ∨ 9 ≤ i) (hj : j=5 ∨ 9 ≤ j) (hk : k=5 ∨ 9 ≤ k) :
    i=5 ∨ j=5 ∨ k=5 := by omega

theorem path_degrees (l : ℕ) (h : 2*5 + 5*l = 25) (g : 5 + 2*(5*l) = 25) :
    False := by omega

/-- A plane meets an ovoid in one or six points. Any projective line
    with at least two ovoid points must therefore be a secant. -/
theorem secant (k : ℕ) (h : 26 + 5*k = 6*6) : k = 2 := by omega

theorem no_concurrent (j : ℕ) (h : 1 + 2*j = 6) : False := by omega

#print axioms unit_mass
#print axioms non_full
#print axioms two_singletons
#print axioms one_edge
#print axioms path_degrees
#print axioms secant
#print axioms no_concurrent
end Lift04
