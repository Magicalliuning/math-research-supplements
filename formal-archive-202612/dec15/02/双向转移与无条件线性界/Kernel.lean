import Mathlib

namespace SchmidtKernel

theorem ratio (z : ℝ) (hz : 2 ≤ z) :
    6 * (1-(2/z)^3) ≤ z^3-3*z-2 := by
  have hz' : 0 < z := by linarith
  have h1 : 2/z ≤ 1 := by rw [div_le_iff₀ hz']; linarith
  have h2 : 0 ≤ 2/z := by positivity
  have h3 : 2*(1-2/z) ≤ z-2 := by
    field_simp
    nlinarith [sq_nonneg (z-2)]
  have h4 : 1-(2/z)^3 ≤ 3*(1-2/z) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1)
                  (show 0 ≤ 2-2/z-(2/z)^2 by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ (z+1)^2-9 by nlinarith)]

theorem near (x y A B C f : ℝ) (hc : 0 ≤ C) (h : 2*C ≤ A+B)
    (hf : 6*(1-f)*x*y ≤ (x-y)^2) :
    12*(1-f)*x*y*C ≤
      (x^2*B+y^2*A-2*x*y*C)+(x^2*A+y^2*B-2*x*y*C) := by
  nlinarith only [mul_le_mul_of_nonneg_right hf hc,
    mul_le_mul_of_nonneg_left h (show 0 ≤ x^2+y^2 by positivity)]

theorem far (x y w A B C f : ℝ)
    (hxy : 0 ≤ x*y) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : 0 ≤ f) (hw : w^2 ≤ 1) (he : w*x=8*y)
    (h : 16*x*y*C ≤ x^2*B + 64*y^2*A) :
    12*(1-f)*x*y*C ≤
      (x^2*B+y^2*A-2*x*y*C)+w^2*(x^2*A+y^2*B-2*x*y*C) := by
  have hc' := mul_nonneg hxy hc
  have hw' : w^2*x^2=64*y^2 := by
    rw [← mul_pow, he]
    ring
  nlinarith only [h, mul_le_mul_of_nonneg_right hw hc',
    mul_nonneg hf hc', mul_nonneg (sq_nonneg y) ha,
    mul_nonneg (sq_nonneg (w*y)) hb, congrArg (· * A) hw']

theorem second_cost (x a b : ℝ) :
    (x+4*a+36*b)^2 ≤ 3/2*x^2 + 3936*(a^2+b^2) := by
  nlinarith only [sq_nonneg (x-2*(4*a+36*b)), sq_nonneg (36*a-4*b)]

theorem cube_cost (t : ℝ) (h : 384/1000 ≤ t) :
    (1-t)*(769+3/2*(1+2/t)) < 480 ∧
    33/100 < 1-5*(1-t)/(12*t) := by
  have ht : 0 < t := by linarith
  constructor
  · field_simp
    nlinarith [sq_nonneg (t-384/1000)]
  · field_simp
    linarith

theorem both_orders (M s₁ s₂ J L k A t : ℝ) (ht : 0 < t)
    (hp : L+s₁ ≤ J*((k+A)*M+(2*s₁+3*s₂)/(12*t)))
    (hq : L+s₂ ≤ J*((k+A)*M+(2*s₂+3*s₁)/(12*t))) :
    L+(1-5*J/(12*t))*((s₁+s₂)/2) ≤ J*(k+A)*M := by
  field_simp at hp hq ⊢
  linarith only [hp,hq]

#print axioms ratio
#print axioms near
#print axioms far
#print axioms second_cost
#print axioms cube_cost
#print axioms both_orders
end SchmidtKernel
