import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Fence
open Finset

theorem simultaneous (x y a b s t u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ex : s = x^2+a^2) (ey : t = y^2+b^2)
    (pair : (u-x*y)^2 ≤ (s-x^2)*(t-y^2)) :
    u ≤ x*y+a*b := by
  rw [ex,ey] at pair
  have e : (u-x*y)^2 ≤ (a*b)^2 := by
    calc
      _ ≤ _ := pair
      _ = _ := by ring
  have p := mul_nonneg ha hb
  by_contra! h
  nlinarith [mul_pos (show 0 < u-x*y-a*b by linarith)
    (show 0 < u-x*y+a*b by linarith)]

theorem transport (x y a b g h k : ℝ) :
 (g*x-h*y+k)^2 + (g*a-h*b)^2 =
 g^2*(x^2+a^2)+h^2*(y^2+b^2)-2*g*h*(x*y+a*b)+2*k*(g*x-h*y)+k^2 := by ring

theorem deficit {ι : Type} (I : Finset ι) (w cost : ι → ℝ) (m : ℝ)
 (hp : ∀ j ∈ I, 0 < w j) (hn : ∑ j ∈ I, w j = 1)
 (hs : ∑ j ∈ I, w j * cost j = m) (hu : ∀ j ∈ I, cost j ≤ m) :
 ∀ j ∈ I, cost j = m := by
 intro j hj
 by_contra bad
 have h : ∑ i ∈ I, w i * cost i < ∑ i ∈ I, w i * m := by
   apply sum_lt_sum
   · intro i hi
     exact mul_le_mul_of_nonneg_left (hu i hi) (hp i hi).le
   · exact ⟨j,hj,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hu j hj) bad) (hp j hj)⟩
 rw [← sum_mul, hn, one_mul, hs] at h
 exact lt_irrefl _ h

theorem opposite (m g h a b Q c : ℝ)
 (hm : 0 ≤ m) (hg : 0 < g) (hh : 0 < h) (hb : b ≤ a)
 (hu : Q + 2*g*h*m*a ≤ c) :
 Q + 2*g*h*m*b ≤ c := by
 have p : 0 ≤ 2*g*h*m := mul_nonneg
   (mul_nonneg (mul_nonneg (by norm_num) hg.le) hh.le) hm
 linarith [mul_le_mul_of_nonneg_left hb p]

theorem mixture (u v r s t : ℝ) :
 t*(r^2-u^2)+(1-t)*(s^2-v^2) =
  t*r^2+(1-t)*s^2-t*(1-t)*(u-v)^2-(t*u+(1-t)*v)^2 := by ring

#print axioms simultaneous
#print axioms transport
#print axioms deficit
#print axioms opposite
#print axioms mixture
end Fence
