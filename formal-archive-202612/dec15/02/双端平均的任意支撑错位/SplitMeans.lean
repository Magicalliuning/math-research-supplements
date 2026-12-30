import Mathlib
namespace SplitMeans

-- Pair the two off-diagonal tests before discarding their squares.
theorem paired (a k l p r G E2 C2 m z2 q f j h E : ℝ)
    (zsq : 0 ≤ a*z2 - 2*l*q + l^2/a*C2)
    (cuts : 0 ≤ a*k^2/2*m - 2*l*k*(j+f) +
      (2*l^2/a)*(4*r-E2-C2/2))
    (gsq : 0 ≤ a*k^2/2*G + 2*l*k*f + (2*l^2/a)*E2 -
      2*a*k^2*p*h - 4*l*k*p*E + 2*a*k^2*p^2*r) :
    2*a*k^2*p*h + 4*l*k*p*E - (8*l^2/a+2*a*k^2*p^2)*r ≤
      a*z2 - 2*l*(q+k*j) + a*k^2/2*(G+m) := by
  linear_combination zsq + cuts + gsq

theorem regroup (a d k l p r D E h : ℝ)
    (hem : E ≤ 2*r+D) (hl : 0 ≤ 2*l-l^2 - 4*l*k*p) :
    (a-d-8*l^2/a-2*(2*l-l^2)+12*l*k*p-2*a*k^2*p^2)*r +
    (d/2+2*(2*l-l^2)-4*l*k*p)*(r-D) -
    2*(1+d/2-2*k+2*l*k-a*k^2*p)*h ≤
      (a-d/2)*r - (d/2)*D - 2*(1+d/2-2*k)*h +
      (2*l-l^2)*(2*r-D-E) - 4*l*k*h +
      2*a*k^2*p*h + 4*l*k*p*E - (8*l^2/a+2*a*k^2*p^2)*r := by
  linear_combination mul_le_mul_of_nonneg_left hem hl

theorem constants (a d k : ℝ)
    (a1 : 319/100 ≤ a) (a2 : a ≤ 320/100)
    (d1 : 19/10 ≤ d) (d2 : d ≤ 191/100)
    (k1 : 192/1000 ≤ k) (k2 : k ≤ 193/1000) :
    let l : ℝ := 3/10
    let p : ℝ := 3/2
    0 ≤ 2*l-l^2 - 4*l*k*p ∧
    251/100 ≤ 1+d-2*k ∧
    53/100 ≤ a-d-8*l^2/a-2*(2*l-l^2)+12*l*k*p-2*a*k^2*p^2 ∧
    162/100 ≤ d/2+2*(2*l-l^2)-4*l*k*p ∧
    0 ≤ 1+d/2-2*k+2*l*k-a*k^2*p ∧
    1+d/2-2*k+2*l*k-a*k^2*p ≤ 152/100 := by
  have apos : 0 < a := by linarith
  have kpos : 0 < k := by linarith
  have l2 := mul_le_mul k1 k1 (by norm_num) kpos.le
  have u2 := mul_le_mul k2 k2 kpos.le (by norm_num)
  have blo : 1175/10000 ≤ a*k^2 := by
    nlinarith [mul_le_mul a1 l2 (by norm_num) apos.le]
  have bhi : a*k^2 ≤ 1193/10000 := by
    nlinarith [mul_le_mul a2 u2 (by positivity) (by norm_num)]
  have av : 8*(3/10:ℝ)^2/a ≤ 226/1000 := by
    rw [div_le_iff₀ apos]
    linarith
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem finish (e r D h A B C H : ℝ)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hd : 0 ≤ r-D) (hd' : r-D ≤ 2*r)
    (cross : h^2 ≤ 2*e*(r-D))
    (ha : 53/100 ≤ A) (hb : 251/100 ≤ B)
    (hc : 162/100 ≤ C) (hh : 0 ≤ H) (hh' : H ≤ 152/100) :
    e/100 + 3*r/100 ≤ B*e + A*r + C*(r-D) - 2*H*h := by
  have mulh : H*h ≤ 152/100 * |h| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self h) hh)
      (mul_le_mul_of_nonneg_right hh' (abs_nonneg _))
  have key : 2*(152/100)*|h| ≤ (5/2)*e + 187/100*(r-D) := by
    have ch : |h|^2 ≤ 2*e*(r-D) := by rwa [sq_abs]
    have rhs : 0 ≤ (5/2)*e + 187/100*(r-D) := by positivity
    apply le_of_sq_le_sq _ rhs
    nlinarith [sq_nonneg ((5/2)*e - 187/100*(r-D)), mul_nonneg he hd]
  nlinarith [mul_le_mul_of_nonneg_right ha hr, mul_le_mul_of_nonneg_right hb he,
             mul_le_mul_of_nonneg_right hc hd]
#print axioms paired
#print axioms regroup
#print axioms constants
#print axioms finish
end SplitMeans
