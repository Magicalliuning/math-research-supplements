import Mathlib
namespace Weights04
set_option maxHeartbeats 360000

theorem odd_valuation (e r s : ℤ) (he : e%2=1) (hs : s= -e - 2*r) :
    s%2=1 := by omega

theorem no_thirteen (n : ℕ) (h : (n:ℚ)/169=1/26) : False := by
  have hn : (2:ℚ)*n=13 := by linarith
  have : 2*n=13 := by exact_mod_cast hn
  omega

theorem same_ends (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (a+b)*(1-2*a-b)+a^2=5/26)
    (hg : (-a-b)*(1+2*a+b)+a^2=5/26) : False := by
  linarith

theorem opposite_mass (a b c x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x+y=1+a+b+c) (he : x^2+y^2+a^2+b^2+c^2=3/13) : False := by
  have hl : 1 < x+y := by linarith
  nlinarith [sq_nonneg (x-y),sq_nonneg a,sq_nonneg b,sq_nonneg c]

theorem sparse_count (n m : ℕ) (h : n+m ≤ 3) (f : n ≠ 1)
    (g : m ≠ 1) (hne : 0 < n+m) :
    (n=0 ∧ 2 ≤ m) ∨ (m=0 ∧ 2 ≤ n) := by omega

theorem unique_sparse (p : ℝ) (hp : p ≤ (1 + 4/Real.sqrt 26)/5) :
    Real.sqrt 26 * p < 2 := by
  have hz : 0 < Real.sqrt 26 := by positivity
  have hu : Real.sqrt 26 < 6 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)]
  have hc := mul_le_mul_of_nonneg_left hp hz.le
  have he : Real.sqrt 26*((1+4/Real.sqrt 26)/5)=(Real.sqrt 26+4)/5 := by
    field_simp
  linarith

theorem merge_weights (a b x y : ℝ) (hb : 0 ≤ b) (h : y ≤ x) :
    a*x+b*y ≤ (a+b)*x := by
  nlinarith [mul_le_mul_of_nonneg_left h hb]

theorem edge_mass (a b T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ T) :
    a*b ≤ T^2/4 := by
  nlinarith [sq_nonneg (a-b)]

theorem large_pair (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (k : ℕ)
    (hk : k=1 ∨ k=2) (ex : 4*(k:ℝ) ≤ 5*x^2)
    (ey : 4*(5-(k:ℝ)) ≤ 5*y^2) :
    11/4 ≤ x+y := by
  rcases hk with hk|hk
  · rw [hk] at ey
    norm_num at ey
    have h : 7/4 ≤ y := by nlinarith
    linarith
  · rw [hk] at ex ey
    norm_num at ex ey
    have h1 : 5/4 ≤ x := by nlinarith
    have h2 : 3/2 ≤ y := by nlinarith
    linarith

theorem impossible_mass (a b c x y : ℝ) (ha : 4/5 ≤ a) (hb : 4/5 ≤ b)
    (hc : 4/5 ≤ c) (hl : 11/4 ≤ x+y)
    (h : a+b+c+x+y=Real.sqrt 26) : False := by
  have hm : 103/20 ≤ Real.sqrt 26 := by linarith
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)]

#print axioms odd_valuation
#print axioms no_thirteen
#print axioms same_ends
#print axioms opposite_mass
#print axioms sparse_count
#print axioms unique_sparse
#print axioms merge_weights
#print axioms edge_mass
#print axioms large_pair
#print axioms impossible_mass
end Weights04
