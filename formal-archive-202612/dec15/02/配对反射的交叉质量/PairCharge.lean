import Mathlib
namespace PairCharge

theorem overlap (Q Z P l X N c C : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 153793/1000000)
    (hC : 47652/100000 ≤ C)
    (hl : 0 ≤ l) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z) (hP : 0 ≤ P)
    (hX : X ≤ (Real.sqrt (Q+Z)+l)^2)
    (hN : (2/5)*(Q+P)-(2/3)*l^2 ≤ N)
    (hcl : 15379/100000 ≤ c) :
    c * (X-N) - C*l^2 ≤ (19971/100000)*Q + (26123/100000)*Z - (6151/100000)*P := by
  let w := Real.sqrt (Q+Z)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = Q+Z := Real.sq_sqrt (by linarith)
  have cs : 2*c*w*l ≤ 10743/100000*w^2 + 22019/100000*l^2 := by
    have h1 := mul_le_mul_of_nonneg_right hc' (mul_nonneg hw hl)
    nlinarith [sq_nonneg (107430*w-153793*l), sq_nonneg w, sq_nonneg l]
  have h1 := mul_le_mul_of_nonneg_left hX hc
  have h2 := mul_le_mul_of_nonneg_left hN hc
  change c*X ≤ c*(w+l)^2 at h1
  have eqw : c*w^2 = c*(Q+Z) := by rw [hw2]
  have hu : c*(X-N)-C*l^2 ≤
      (3*c/5+10743/100000)*Q + (c+10743/100000)*Z-(2*c/5)*P+
      (5*c/3+22019/100000-C)*l^2 := by
    linear_combination h1 + h2 + cs + eqw + (10743/100000)*hw2
  have hq : 3*c/5+10743/100000 ≤ 19971/100000 := by linarith
  have hz : c+10743/100000 ≤ 26123/100000 := by linarith
  have hp : 6151/100000 ≤ 2*c/5 := by linarith
  have hc2 : 5*c/3+22019/100000-C ≤ 0 := by linarith
  linear_combination hu + mul_le_mul_of_nonneg_right hq hQ +
     mul_le_mul_of_nonneg_right hz hZ + mul_le_mul_of_nonneg_right hp hP +
     mul_le_mul_of_nonneg_right hc2 (sq_nonneg l)

theorem balance (x y : ℝ) :
    (19971/100000)*x^2 - (6151/100000)*y^2 ≤
      (692415/1000000)*x^2 + (179926/100000)*y^2 - 2*x*y +
      (23826/100000)*(x-y)^2 := by
  nlinarith [sq_nonneg (73096*x-123826*y), sq_nonneg x, sq_nonneg y]

theorem zcost (z : ℝ) (hz : 0 ≤ z) :
    (26123/100000)*z ≤ (38483/100000 + 519704/200000 - 2)/2*z := by
  linarith

#print axioms overlap
#print axioms balance
#print axioms zcost
end PairCharge
