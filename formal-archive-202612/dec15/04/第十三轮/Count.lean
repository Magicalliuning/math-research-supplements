import Mathlib
namespace Count04
set_option maxHeartbeats 500000

theorem binary_deviation (a b k : ℝ) (h : k*a+(25-k)*b=1) :
    a-1/25=(25-k)*(a-b)/25 ∧ b-1/25=(-k)*(a-b)/25 := by
  constructor <;> linarith

theorem zero_budget (S : ℝ) (h : (1+S)/25 < 49/625)
    (hn : 24^2 ≤ 600*S) : False := by linarith

theorem conditional_stab (s P : ℝ) (hs : 1/5 ≤ s)
    (h : 5*s^2+20*s^3+5/2*(1-s)^2 ≤ 25*P) : 49/625 ≤ P := by
  have ht : 0 ≤ (s-1/5)^2*(20*s+31/2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem residue_point (u v n m e : ℤ)
    (h : u = 124 - 4*v - 5*n - m) (hn : n = 4 - 4*e) :
    u % 4 = (104-m) % 4 := by omega

theorem exact_cover (m t : ℕ) (ht : t = 12)
    (h : 6*m+4*t ≤ 624) (h4 : 4 ∣ m)
    (bad : m=96 → 5 ∣ 6) : m ≤ 93 := by
  have hm : m ≠ 96 := fun eq => (by norm_num : ¬ (5 ∣ (6:ℕ))) (bad eq)
  omega

theorem class_bound (m t D : ℕ) (ht : 12 ≤ t)
    (hD : D+6*m+4*t=624) (h12 : t=12 → m ≤ 93)
    (hr : ((104-m)%4)*(156-D) ≤ 31*D) :
    m ≤ 93 ∧ (m=93 → t ≤ 13) := by
  by_cases h : t=12
  · exact ⟨h12 h, by omega⟩
  have h95 : m ≠ 95 := by
    intro hx
    rw [hx] at hr
    norm_num at hr
    omega
  have h94 : m ≠ 94 := by
    intro hx
    rw [hx] at hr
    norm_num at hr
    omega
  constructor
  · omega
  · intro hx
    rw [hx] at hr
    norm_num at hr
    omega

theorem incidence_support (l k : ℝ) (hl : 0 < l)
    (h : (6*l)^2 ≤ k*(10*l+l^2/6)) : 216*l ≤ k*(60+l) := by
  apply le_of_mul_le_mul_left _ hl
  nlinarith

theorem no_split (x y a b : ℝ) (hx : 12 ≤ x) (hy : 12 ≤ y) (ht : 97 ≤ x+y)
    (ha : 216*x ≤ a*(60+x)) (hb : 216*y ≤ b*(60+y)) (hu : a+b ≤ 161) : False := by
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 60+y by linarith)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 60+x by linarith)
  have h3 := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (show 0 ≤ 60+x by linarith) (show 0 ≤ 60+y by linarith))
  have h4 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  linarith

theorem mantel (n m s : ℝ) (hc : (2*m)^2 ≤ n*s)
    (hd : s ≤ n*m) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    4*m ≤ n^2 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h]
    nlinarith [sq_nonneg n]
  apply le_of_mul_le_mul_left _ h
  nlinarith [mul_le_mul_of_nonneg_left hd hn]

theorem incompatible (m n t : ℕ) (hbig : 97 ≤ m+n) (hn : n ≤ 11)
    (bound : m ≤ 93 ∧ (m=93 → t ≤ 13)) (hcap : 6*m+4*t ≤ 624)
    (htree : 24*n ≤ 4*t+n^2+20) : False := by
  have h4 : n=4 := by
    by_contra h
    have h5 : 5 ≤ n := by omega
    have hsq : n^2+55 ≤ 16*n := by
      have hq : (n:ℤ)^2+55 ≤ 16*n := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ n-5 by omega) (show (0:ℤ) ≤ 11-n by omega)]
      exact_mod_cast hq
    omega
  rw [h4] at htree
  norm_num at htree
  have hx : m=93 := by omega
  have hy := bound.2 hx
  omega

#print axioms binary_deviation
#print axioms zero_budget
#print axioms conditional_stab
#print axioms residue_point
#print axioms exact_cover
#print axioms class_bound
#print axioms incidence_support
#print axioms no_split
#print axioms mantel
#print axioms incompatible
end Count04
