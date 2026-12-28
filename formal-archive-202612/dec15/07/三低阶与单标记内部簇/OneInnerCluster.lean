import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace OneInnerCluster

variable {K : Type*} [Field K]

theorem innerScale (t z : K) (ht : t ≠ 0) (hz : z ≠ 0) (n j m : ℤ) :
    z^(n-j)*t^j / z^n = (t/z)^m * (z/t)^(m-j) := by
  rw [show z/t=(t/z)⁻¹ by rw [inv_div], inv_zpow, ← zpow_neg, ← zpow_add₀ (div_ne_zero ht hz)]
  rw [show m + -(m-j) = j by omega,div_zpow]
  rw [mul_comm, mul_div_assoc, ← zpow_sub₀ hz,show n-j-n = -j by omega,
    zpow_neg, div_eq_mul_inv]

theorem systemPair (a b u v r s : K)
    (h₀ : u+v+r=0) (h₁ : a*u+b*v+s=0) :
    s-a*r = -(b-a)*v ∧ (b-a)*u=s-b*r := by
  constructor
  · linear_combination h₁ - a*h₀
  · linear_combination b*h₀ - h₁

theorem recoverDerivative (x y x' μ₁ μ₂ η₁ η₂ s₁ s₂ θ : K)
    (h₁ : (x'+μ₁)*(y+s₁)=θ*(x+μ₁*y+η₁))
    (h₂ : (x'+μ₂)*(y+s₂)=θ*(x+μ₂*y+η₂)) :
    (s₁-s₂)*x'=(θ-1)*(μ₁-μ₂)*y+θ*(η₁-η₂)-μ₁*s₁+μ₂*s₂ := by
  linear_combination h₁-h₂

theorem quadratic (θ a b c : K) (hθ : θ ≠ 0) (h₁ : θ ≠ 1)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (ha : 2*a=θ*a) (hb : b=θ*b) (hc : 0=θ*c) :
    θ=2 ∧ a ≠ 0 ∧ b=0 ∧ c=0 := by
  have hz := (mul_eq_zero.mp hc.symm).resolve_left hθ
  have hb' : (θ-1)*b=0 := by linear_combination -hb
  have hy := (mul_eq_zero.mp hb').resolve_left (sub_ne_zero.mpr h₁)
  have hx : a ≠ 0 := hn.resolve_right (by simp [hz,hy])
  exact ⟨(mul_right_cancel₀ hx ha).symm,hx,hy,hz⟩

theorem intercept (k l t s m d v : K)
    (h : 2*k*s=l+m) (j : k*s^2=t+d) (e : v*s=m*s-d) :
    4*k*t=l^2+2*l*v+m*(2*v-m) := by
  linear_combination (l-m+2*v+2*k*s)*h - 4*k*j - 4*k*e

theorem collinear (l c n₁ n₂ n₃ u₁ u₂ u₃ : K)
    (h₁ : c=2*l*n₁+u₁) (h₂ : c=2*l*n₂+u₂) (h₃ : c=2*l*n₃+u₃) :
    (n₂-n₁)*u₃ + (n₁-n₃)*u₂ + (n₃-n₂)*u₁ = 0 := by
  linear_combination (n₂-n₃)*h₁+(n₃-n₁)*h₂+(n₁-n₂)*h₃

theorem kernelImage (G H A J : K) (hj : J-A ≠ 0) (hh : H-A ≠ 0) :
    (G-J)/(J-A)-(H-J)/(J-A)*((G-A)/(H-A))=(G-H)/(H-A) := by
  field_simp
  ring

theorem secondProjection (F G H A J : K)
    (hj : J-A ≠ 0) (hf : F-A ≠ 0) (hg : G-H ≠ 0) :
    (G-J)/(J-A)*((H-A)/(G-H)) -
      (F-J)/(J-A)*((G-A)/(F-A))*((H-A)/(G-H)) =
    (G-F)/(F-A)*((H-A)/(G-H)) := by
  field_simp
  ring

theorem chord (G H A J t u : K) (hj : J-A ≠ 0) (hh : H-A ≠ 0)
    (h : (G-A)*t+(H-A)*u=0) :
    (G-J)/(J-A)*t + (H-J)/(J-A)*u=(G-H)/(H-A)*t := by
  have he : u= -((G-A)/(H-A))*t := by
    field_simp
    linear_combination h
  rw [he, kernelImage G H A J hj hh |>.symm]
  ring

theorem dominant (A B C F G : ℝ)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hab : 6*B ≤ 5*A) (hf : 12*F < C) (hg : -C < 12*G) :
    (A-B)*(-C) + (-A)*G + B*F < 0 := by
  nlinarith [mul_lt_mul_of_pos_left hf hb, mul_lt_mul_of_pos_left hg ha,
    mul_le_mul_of_nonneg_right hab hc.le]

theorem rowSlope (F G H A : K) (hf : F-A ≠ 0) (hg : G-A ≠ 0)
    (hh : H-A ≠ 0) (hd : G-H ≠ 0) :
    1/(G-A) - 1/(F-A) = -((G-F)/(F-A)*((H-A)/(G-H))) *
      (1/(H-A)-1/(G-A)) := by
  field_simp
  ring

theorem kernelTwo (x y z a b c d e : K) (hab : b ≠ a) (hde : e ≠ d)
    (h₀ : x+y+z=0) (h₁ : a*x+b*y+c*z=0) (h₂ : d*x+d*y+e*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hz : z=0 := by
    apply (mul_eq_zero.mp (show (e-d)*z=0 by linear_combination h₂ - d*h₀)).resolve_left
    exact sub_ne_zero.mpr hde
  have hy : y=0 := by
    apply (mul_eq_zero.mp (show (b-a)*y=0 by
      linear_combination h₁ - a*h₀ - (c-a)*hz)).resolve_left
    exact sub_ne_zero.mpr hab
  exact ⟨by simpa [hy,hz] using h₀,hy,hz⟩

theorem moveCenter (R k l t a b c i s Y v : K)
    (h₂ : R*k=c)
    (h₁ : R*l-b+a=2*c*s)
    (h₀ : R*t-v+a*s= c*s^2) :
    R*(l-2*k*i)-b+a=2*c*(s-i) ∧
    R*(k*i^2-l*i+t)+b*i-v+a*(s-i)=c*(s-i)^2 ∧
    R*(k*Y^2+l*Y+t)-b*Y-v+a*(Y+s)=c*(Y+s)^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁ - 2*i*h₂
  · linear_combination i^2*h₂ - i*h₁ + h₀
  · linear_combination Y^2*h₂ + Y*h₁ + h₀

theorem centerBounds (d D r a b c t : ℝ)
    (hd : 1 ≤ d) (hD : d ≤ D) (hr : r = 2*(D-d))
    (ha : 1-d ≤ a) (hb : 1-D ≤ b) (hc : c = -2*d)
    (ht : min (min (r+b) 0) a ≤ c+t) :
    1+d ≤ t ∧ 2 ≤ a+t ∧ 2 ≤ c+2*t := by
  have h : 1-d ≤ min (min (r+b) 0) a :=
    le_min (le_min (by linarith) (by linarith)) ha
  exact ⟨by linarith,by linarith,by linarith⟩

theorem kernelSpecial (v w q r s ξ : K) (h : r = -q)
    (h₀ : r*ξ+w*s-v=0) : v-w*s+q*ξ=0 := by
  linear_combination -h₀ + ξ*h

theorem gapWeight (f g h r : ℝ) (hf : f < g) (hg : g < h)
    (hr : f ≤ r) (hh : r ≤ h-2) :
    0 < h-1-r-(h-f)/(g-f)*max (g-1-r) 0 := by
  rcases le_total (g-1-r) 0 with h₀|h₀
  · rw [max_eq_right h₀,mul_zero]
    linarith
  · rw [max_eq_left h₀, div_mul_eq_mul_div,sub_pos,div_lt_iff₀ (sub_pos.mpr hf)]
    nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < (r+1-f) by linarith)]

theorem ratioControl (a b x y z : ℝ) (hb : 0 ≤ b)
    (hx : b ≤ 2*a) (hy : 0 ≤ x) (hz : z = x*b)
    (ht : y = a+z) : a ≤ y ∧ y ≤ (1+2*x)*a := by
  exact ⟨by nlinarith [mul_nonneg hy hb],by nlinarith⟩

end OneInnerCluster
#print axioms OneInnerCluster.innerScale
#print axioms OneInnerCluster.systemPair
#print axioms OneInnerCluster.recoverDerivative
#print axioms OneInnerCluster.quadratic
#print axioms OneInnerCluster.intercept
#print axioms OneInnerCluster.collinear
#print axioms OneInnerCluster.kernelImage
#print axioms OneInnerCluster.secondProjection
#print axioms OneInnerCluster.chord
#print axioms OneInnerCluster.dominant
#print axioms OneInnerCluster.rowSlope
#print axioms OneInnerCluster.kernelTwo
#print axioms OneInnerCluster.moveCenter
#print axioms OneInnerCluster.centerBounds
#print axioms OneInnerCluster.kernelSpecial
#print axioms OneInnerCluster.gapWeight
#print axioms OneInnerCluster.ratioControl
