import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace DirectionLift

variable {K : Type*} [Field K]

theorem secondCoefficient (r s n m y z : K) (h : r=y+s*z) :
    m*y+s*(m-n)*z=m*r-s*n*z := by
  rw [h]
  ring

theorem directionForm (x y a b c p q r : K)
    (h : p=x+y*a) (j : q=x+y*b) (k : r=x+y*c) :
    (b-c)*p+(c-a)*q+(a-b)*r=0 := by
  rw [h,j,k]
  ring

theorem specialize (r s x y : K) (hr : s-r ≠ 0) (hs : 1-r ≠ 0)
    (h : (1-r)*((s-r)*x)+(r-s)*((1-r)*y)=0) : x=y := by
  have hz : ((1-r)*(s-r))*(x-y)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hs hr))

theorem dividePowers (u : K) (h : u ≠ 0) (a b d m n : ℤ)
    (he : a*m=b*n+d) : (u^m)^a=(u^n)^b*u^d := by
  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ h, mul_comm m, he, mul_comm b]

theorem scaledPower (u X Y : K) (hu : u ≠ 0) (a b d m n : ℤ)
    (he : a*m=b*n+d) (e : X=Y*u^m) :
    X^a=Y^a*(u^n)^b*u^d := by
  rw [e,mul_zpow,dividePowers u hu a b d m n he,mul_assoc]

theorem interpolation (p t z r f g : K) (hf : 1-f ≠ 0) (h : p=1+(g-f)*z)
    (j : t=1+(1-f)*z) (k : r=(1-g)/(1-f)) : p=r+(1-r)*t := by
  have he := (eq_div_iff hf).mp k
  rw [h,j]
  linear_combination z*he

theorem drift (f g p t y z a b c m n : K)
    (h : z=(t-1)/(1-f))
    (j : p*(b*p+g*n*z)=y*(a+f*m*z)+(1-y)*c*t^2) :
    (1-y)*c*t^2=b*p^2-y*a+(1-t)/(1-f)*(y*f*m-p*g*n) := by
  have he : (1-t)/(1-f) = -z := by
    rw [h,← neg_div]
    congr 1
    ring
  rw [he]
  linear_combination -j

theorem balanced (M n h w c : ℝ)
    (e : M^2*(h+w)=n) : (h^2*(h+w)*c*M)^2 = h^4*(h+w)*c^2*n := by
  rw [← e]
  ring

theorem exceptionalBound (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 6/5)
    (hb : b ≤ 7/10) : a*b < 9/10 := by
  nlinarith [mul_le_mul_of_nonneg_left hb ha]

theorem removeDrift (u v w : ℝ) (h : 9*u ≤ 10*v)
    (k : 10*w < 9*u) : w < v := by linarith

end DirectionLift
#print axioms DirectionLift.secondCoefficient
#print axioms DirectionLift.directionForm
#print axioms DirectionLift.specialize
#print axioms DirectionLift.dividePowers
#print axioms DirectionLift.scaledPower
#print axioms DirectionLift.interpolation
#print axioms DirectionLift.drift
#print axioms DirectionLift.balanced
#print axioms DirectionLift.exceptionalBound
#print axioms DirectionLift.removeDrift
