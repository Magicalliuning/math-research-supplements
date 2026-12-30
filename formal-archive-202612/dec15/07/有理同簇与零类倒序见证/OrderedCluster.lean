import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace OrderedCluster

variable {K : Type*} [Field K]

theorem innerBridge (i j m f n l s : ℝ) :
    1-(i-f-l*(n-f))*s + (i-j)*s =
      1-(m-f-l*(n-f))*s + (m-j)*s := by ring

theorem outerBridge (u j m f n l s : ℝ) :
    1+(u-j)*s+(j-f-l*(n-f))*s =
      2-(1-(m-f-l*(n-f))*s)+(u-m)*s := by ring

theorem noCycle (x y w : ℝ)
    (h : w ≤ x-y) (g : 2-w ≤ y-x) : False := by linarith

theorem control (x y w : ℝ) (hw : w ≤ 0)
    (h : x < 0 → w ≤ x-y)
    (g : y < 0 → 2-w ≤ y-x) :
    0 ≤ y ∧ w ≤ x ∧ 0 < 2-w+x := by
  have hy : 0 ≤ y := by
    by_contra! hneg
    have hh := g hneg
    exact noCycle x y w (h (by linarith)) hh
  have hx : w ≤ x := by
    by_cases ha : x < 0
    · linarith [h ha]
    · linarith
  exact ⟨hy, hx, by linarith⟩

theorem uniqueStep (x w j m s : ℝ)
    (hx : w ≤ x) (hj : j < m) (hs : 0 < s) :
    w < 1+x ∧ w < w+(m-j)*s := by
  exact ⟨by linarith, lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hj) hs)⟩

theorem pivotKill (x y a b c d : K) (h : a*d-b*c ≠ 0)
    (u : a*x+b*y=0) (v : c*x+d*y=0) : x=0 ∧ y=0 := by
  have hx : (a*d-b*c)*x=0 := by linear_combination d*u-b*v
  have hy : (a*d-b*c)*y=0 := by linear_combination a*v-c*u
  exact ⟨(mul_eq_zero.mp hx).resolve_left h,(mul_eq_zero.mp hy).resolve_left h⟩

theorem threeOrders (a b c d e h x y : K)
    (ha : a ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0)
    (p : a+b*x+c*y=0) (q : d*x+e*y=0) (r : h*y=0) : False := by
  have hy := (mul_eq_zero.mp r).resolve_left hh
  rw [hy, mul_zero, add_zero] at q
  have hx := (mul_eq_zero.mp q).resolve_left hd
  rw [hx, hy] at p
  exact ha (by simpa using p)

theorem swapLeading (s t A J U V E : K) (h : U+V+t=0)
    (g : A*U+J*V+s+E=0) :
    s-A*t+(J-A)*V+E=0 ∧ s-J*t+(A-J)*U+E=0 := by
  constructor
  · linear_combination g - A*h
  · linear_combination g - J*h

theorem cusp (u b a R x y X : K) (k Q : ℕ)
    (hb : b ≠ 0) (hR : R ≠ 0)
    (h : u*X^Q=R*x) (g : b*X^k= -a*y) :
    x^k = (u^k/R^k)*((-a/b)^Q)*y^Q := by
  have h1 : x=u/R*X^Q := by
    field_simp
    linear_combination -h
  have h2 : -a/b*y=X^k := by
    field_simp
    linear_combination -g
  rw [h1, mul_pow, div_pow, mul_assoc, ← mul_pow, h2, ← pow_mul, ← pow_mul,
    Nat.mul_comm Q k]

theorem blockPower (X A B t : K) (k Q : ℕ) (h : A = X^k) (r : B=t*X^Q) :
    B^k=t^k*A^Q := by
  rw [r,h,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm Q k]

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

end OrderedCluster
#print axioms OrderedCluster.innerBridge
#print axioms OrderedCluster.outerBridge
#print axioms OrderedCluster.noCycle
#print axioms OrderedCluster.control
#print axioms OrderedCluster.uniqueStep
#print axioms OrderedCluster.pivotKill
#print axioms OrderedCluster.threeOrders
#print axioms OrderedCluster.swapLeading
#print axioms OrderedCluster.cusp
#print axioms OrderedCluster.blockPower
#print axioms OrderedCluster.intercept
#print axioms OrderedCluster.collinear
#print axioms OrderedCluster.kernelImage
#print axioms OrderedCluster.secondProjection
