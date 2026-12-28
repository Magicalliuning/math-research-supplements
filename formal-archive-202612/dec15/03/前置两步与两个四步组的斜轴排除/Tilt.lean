import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace Tilt

theorem cubic (R x y : ℝ) (h1 : 1/2 ≤ x) (h2 : 1/2 ≤ y)
    (h3 : 0 < R) (h : R*(4*x^3-3*x)<R*(4*y^3-3*y)) : x<y := by
  by_contra! le
  have p := lt_of_mul_lt_mul_left h (le_of_lt h3)
  have u : 3 ≤ 4*(x^2+x*y+y^2) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr u)]

theorem threshold (p R y c : ℝ) (hR : 0 < R) (hy : 1/2 ≤ y)
    (hc : c = R*(4*y^3-3*y)) (h : 27*R^2*p < (4*p-c)^3) : R*y^3 < p ∨ 8*p < R := by
  by_cases h0 : 8*p < R
  · exact Or.inr h0
  left
  by_contra! h1
  set a := 4*p-c
  set b := 3*R*y
  have h2 : 3*R/2 ≤ b := by unfold b; nlinarith
  have h4 : 3*R/2 ≤ a := by
    by_contra! hle
    have ht : 0 ≤ a^2+a*(3*R/2)+(3*R/2)^2 := by nlinarith [sq_nonneg (a+3*R/4)]
    have hr := mul_nonneg (sub_nonneg.mpr hle.le) ht
    have hw := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr (le_of_not_gt h0))
    nlinarith
  have h5 : a ≤ b := by unfold a b; linarith
  have h6 : 27*R^2 ≤ 4*(a^2+a*b+b^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h2)]
  have h7 : 4*p+b-a = 4*R*y^3 := by unfold a b; linarith
  have h8 : b^3 = 27*R^2*(R*y^3) := by unfold b; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6),
    congrArg (· * R^2) h7]

theorem shear (m k p T z U V : ℝ) (hp : p*k = 1) (ht : T=1+k*m) :
    p*(T+z)+m*z-T*V = T*(p*(1+z)-V) ∧
    2*p*(T+z)+2*m*z+T*(U-V)=T*(2*p*(1+z)+U-V) := by
  have q : p*T=p+m := by rw [ht]; nlinarith [congrArg (· * m) hp]
  constructor <;> nlinarith [congrArg (· * z) q]

theorem integral (u v a b z : ℝ) :
    (u+v-2*a*z)*(2+2*z+b*(u-v)) =
      (u+v)*(2+b*(u-v))+(2*(u+v)-2*a*(2+b*(u-v)))*z-4*a*z^2 := by ring

theorem slope (k m t : ℝ) (ht : 0<t) (h : 0≤k) (hm : 0<m) :
    m/(1+k*m) * t ≤ m*t := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+k*m)).mpr
  nlinarith [mul_nonneg (mul_nonneg hm.le ht.le) (mul_nonneg h hm.le)]

theorem debt (z y u v k : ℝ) (h : 0 ≤ k)
    (hy : 0 ≤ y) (hh : z ≤ y) (hv : 0 ≤ v)
    (ha : 0 ≤ 1+z-k*(u-v*z)) :
    z*(1+z-k*(u-v*z))^2 ≤ y*(1+y-k*(u-v*y))^2 := by
  have le : 1+z-k*(u-v*z) ≤ 1+y-k*(u-v*y) := by
    nlinarith [mul_nonneg (mul_nonneg h hv) (sub_nonneg.mpr hh)]
  apply mul_le_mul hh _ (sq_nonneg _) hy
  nlinarith

#print axioms cubic
#print axioms threshold
#print axioms shear
#print axioms integral
#print axioms slope
#print axioms debt
end Tilt
