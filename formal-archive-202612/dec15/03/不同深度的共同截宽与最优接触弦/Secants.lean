import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Secants
open Finset
theorem before (a d x u s v : ℝ) (ha : 0<a) (line : v = u+a*s)
 (conc : d*u+(a-d)*v ≤ a*x) : u+(a-d)*s ≤ x := by
 rw [line] at conc
 apply le_of_mul_le_mul_left _ ha
 linarith

theorem after (a z x u s v : ℝ) (ha : 0<a) (line : v = u+a*s)
 (conc : z*u+a*x ≤ (a+z)*v) : x ≤ u+(a+z)*s := by
 rw [line] at conc
 apply le_of_mul_le_mul_left _ ha
 linarith

theorem couple {ι κ : Type} (I : Finset ι) (J : Finset κ)
 (k d x : ι → ℝ) (m z y : κ → ℝ) (a u s b : ℝ)
 (ha : 0<a) (hu : b≤u)
 (hk : ∀ i ∈ I, 0 ≤ k i) (hd : ∀ i ∈ I, 0 ≤ d i)
 (hm : ∀ j ∈ J, 0 ≤ m j) (hz : ∀ j ∈ J, 0 ≤ z j)
 (hx : ∀ i ∈ I, u+(a-d i)*s ≤ x i)
 (hy : ∀ j ∈ J, y j ≤ u+(a+z j)*s)
 (he : ∑ i ∈ I, k i*(a-d i) = ∑ j ∈ J, m j*(a+z j)) :
 ∑ j ∈ J, m j*y j + ((∑ i ∈ I, k i) - (∑ j ∈ J, m j))*b ≤ ∑ i ∈ I, k i*x i := by
 have h1 : (∑ j ∈ J, m j) * a ≤ ∑ j ∈ J, m j*(a+z j) := by
   rw [sum_mul]
   exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hz j hj)) (hm j hj)
 have h2 : ∑ i ∈ I, k i*(a-d i) ≤ (∑ i ∈ I, k i)*a := by
   rw [sum_mul]
   exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sub_le_self a (hd i hi)) (hk i hi)
 have h3 := le_of_mul_le_mul_right (h1.trans (he ▸ h2)) ha
 have h4 : (∑ j ∈ J, m j*y j) ≤
    (∑ j ∈ J, m j)*u + (∑ j ∈ J, m j*(a+z j))*s := by
   rw [sum_mul, sum_mul, ← sum_add_distrib]
   apply sum_le_sum
   intro j hj
   linarith [mul_le_mul_of_nonneg_left (hy j hj) (hm j hj)]
 have h5 : (∑ i ∈ I, k i)*u + (∑ i ∈ I, k i*(a-d i))*s ≤ ∑ i ∈ I, k i*x i := by
   rw [sum_mul, sum_mul, ← sum_add_distrib]
   apply sum_le_sum
   intro i hi
   linarith [mul_le_mul_of_nonneg_left (hx i hi) (hk i hi)]
 rw [he] at h5
 linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h3)]

#print axioms before
#print axioms after
#print axioms couple
end Secants
