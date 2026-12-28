import Mathlib
namespace RepairBalance

theorem sameSector (c m n v τ a b : ℝ)
    (cs : c < 2/1000) (me : m < 45/10000)
    (ht : 0 < τ) (lt : τ < 39/100)
    (la : a < 142/100)
    (hb : 0 ≤ b)
    (hv : v = n^2 - (τ*b)^2)
    (hc : n - τ*a ≤ c) (hm : a - b ≤ m)
    (hn : 0 ≤ n) : v < 5/1000 := by
  have nd : n - τ*b < 38/10000 := by
    have p := mul_lt_mul_of_pos_left (show a-b < 45/10000 by linarith) ht
    linarith
  have nb : n < 56/100 := by
    have p := mul_lt_mul_of_pos_left la ht
    linarith
  have hh : 0 ≤ τ*b := mul_nonneg ht.le hb
  by_cases h : τ*b ≤ n
  · nlinarith [mul_nonneg (show 0 ≤ 38/10000-(n-τ*b) by linarith)
        (show 0 ≤ n+τ*b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ τ*b-n by linarith)
        (show 0 ≤ τ*b+n by linarith)]

theorem price (ε c x y : ℝ) (hp : 0 < ε)
    (hy : 0 ≤ y) (cs : 0 ≤ ε^2*c + 2*ε*x + y) :
    -2*x-y ≤ ε*c + y/ε := by
  field_simp
  nlinarith [mul_nonneg hp.le hy]

theorem cut (a x y : ℝ) (h : x+y ≤ a) (hp : 0 ≤ x+y) :
    4*x*y ≤ a*(x+y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp, sq_nonneg (x-y)]

theorem product (a : ℝ) (ha : 0 < a) (h : a ≤ 1) :
    (1+a^2)^2 + 4*(1+a^2)/a^2*a^5 + 16/a^4*(a*a^5/4)
      ≤ 1+15*a^2 := by
  have k1 : 0 ≤ (1-a)*a^2*(4*a^2+5*a+9) := by
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg a)) (by positivity)
  apply sub_nonneg.mp
  convert k1 using 1
  field_simp
  ring

theorem finalBound (a s g w : ℝ)
    (hs : 0 ≤ s) (hc : s ≤ 6) (hn : g ≤ 1+15*a^2)
    (hm : w ≤ s*g+80*a^2) :
    w ≤ s+170*a^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hn hs, mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg a)]

#print axioms sameSector
#print axioms price
#print axioms cut
#print axioms product
#print axioms finalBound
end RepairBalance
