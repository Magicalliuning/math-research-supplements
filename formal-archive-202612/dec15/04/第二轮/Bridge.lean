import Mathlib

namespace Joint04
open Complex Finset
set_option maxHeartbeats 550000

/-- Scalar slot estimate. Does not require a lower bound for the Weyl coefficient. -/
theorem slot (x y : ℂ) (a u v : ℝ) (ha : 0 ≤ a)
    (hx : normSq x = a*u) (hy : normSq y = a*v) :
    a * ((u-v)/2)^2 ≤ 2*(u+v)*normSq ((x+y)/2) := by
  rcases ha.eq_or_lt with he|he
  · have hxx : x = 0 := by apply normSq_eq_zero.mp; rw [hx, ← he, zero_mul]
    have hyy : y = 0 := by apply normSq_eq_zero.mp; rw [hy, ← he, zero_mul]
    simp [hxx, hyy, ← he]
  have hk : (normSq x - normSq y)^2 ≤
      2*(normSq x + normSq y)*normSq (x+y) := by
    have ht := mul_le_mul_of_nonneg_right
       (show normSq (x-y) ≤ 2*(normSq x+normSq y) by
         simp only [normSq_apply, sub_re, sub_im]
         nlinarith [sq_nonneg (x.re+y.re), sq_nonneg (x.im+y.im)])
       (normSq_nonneg (x+y))
    refine le_trans ?_ ht
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im]
    nlinarith [sq_nonneg (2*(x.re*y.im-x.im*y.re))]
  rw [hx, hy] at hk
  have h2 : normSq ((x+y)/2) = normSq (x+y)/4 := by
    rw [map_div₀]
    norm_num
  rw [h2]
  apply le_of_mul_le_mul_left _ he
  linarith

theorem phase_weight {ι : Type*} [Fintype ι] (A d p f : ι → ℝ)
    (hn : ∀ i, 0 ≤ d i) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, A i*d i ≤ 2*p i*f i)
    (ha : ∀ i, 1/27 ≤ A i) (hp : ∀ i, p i ≤ 6/5) :
    (26:ℝ)^2/2 * ∑ i, d i ≤ 547560*((∑ i, f i)/25) := by
  have h (i : ι) : d i ≤ (324/5)*f i := by
    linarith [hs i, mul_le_mul_of_nonneg_right (ha i) (hn i),
      mul_le_mul_of_nonneg_right (hp i) (hf i)]
  have hb := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum] at hb
  linarith

theorem scalings (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht2 : t^2 ≤ 8450/10^12) (hu2 : u^2 ≤ 8450/1500000) :
    t+u+t*u ≤ 76/1000 := by
  have h : t ≤ 1/10000 := by nlinarith
  have g : u ≤ 751/10000 := by nlinarith
  nlinarith [mul_le_mul h g hu (by norm_num)]

theorem gram_residual (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x^2 ≤ (1/13+1/10^6)*(1/10^12)) (k : b^2 ≤ (1/25)*(1/10^12)) :
    x ≤ (28/100)/10^6 ∧ b ≤ (1/5)/10^6 := by
  constructor <;> nlinarith

/-- Interpolate V(s)=s*A+s²*B from V(s),V(s/2). -/
theorem two_points (s a b : ℝ) :
    s^2*(a+b) = (2-s)*(s*a+s^2*b) - (4-4*s)*((s/2)*a+(s/2)^2*b) := by ring

#print axioms slot
#print axioms phase_weight
#print axioms scalings
#print axioms gram_residual
#print axioms two_points
end Joint04

namespace Joint04
set_option maxHeartbeats 500000

/-- Comparison with the exact reflection about the centre column space.
   The scalar inputs are identified with physical contractions in the note. -/
theorem swap_law (E S c m d H t e : ℝ)
    (he : 2*E-S = c*(m/2-1)+d)
    (hh : H/8 = 2*S+2*E-(2*c+e)+3*t) :
    H/8 = c*m/2 + 3*(S-c) + d - e + 3*t := by linarith

theorem swap_near (m d H t S e : ℝ)
    (h : H/8 = (1/26)*m/2 + 3*(S-1/26) + d - e + 3*t)
    (hh : H ≤ 0) (he : e ≤ 1/10^12) (hd : -(1/10^6) ≤ d)
    (ht : -(28/100)/10^6 ≤ t) (hs : -(1/5)/10^6 ≤ S-1/26) :
    m < (1/88)^2 := by linarith

theorem flat_law (m E H : ℝ)
    (he : 2*E-1/26 = (1/26)*(m/2-1))
    (hh : H/8 = 2*E) :
    H = 4*(1/26)*m := by linarith

/-- An exact alternative: quartic or strictly positive eighth-order onset. -/
theorem even_profile (r b t : ℝ) :
    (1-t+r*t)^2 + 4*b*t*(1-t) - 1 =
      t*(2*(r-1)+4*b) + t^2*((r-1)^2-4*b) := by ring

#print axioms swap_law
#print axioms swap_near
#print axioms flat_law
#print axioms even_profile
end Joint04
