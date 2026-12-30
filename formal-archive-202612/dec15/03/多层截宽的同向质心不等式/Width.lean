import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Width
theorem truncation (t q ell s : ℝ) (hq : 0 ≤ q) (hs : s ≤ t) :
 t^2-ell^2-2*q*(t^2-ell*s)+q^2*(t^2-s^2) ≤
 t^2*(1-q)^2 - (max (ell-t*q) 0)^2 := by
 have p : (max (ell-t*q) 0)^2 ≤ (ell-s*q)^2 := by
   rcases le_total (ell-t*q) 0 with h|h
   · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
     exact sq_nonneg _
   · rw [max_eq_left h]
     apply pow_le_pow_left₀ h
     exact sub_le_sub_left (mul_le_mul_of_nonneg_right hs hq) _
 linarith
theorem negative (D k q : ℝ) :
 2*D*(D-k)*q - (D-k*q)^2 + D^2*(1-q)^2 = (D^2-k^2)*q^2 := by ring
theorem cancel (T C a A s H q : ℝ)
 (h : C = T-A^2/12) (hs : s ≤ T-a^2/12) :
 2*q*(H-C) ≤ T-C-2*q*(T-H)+q^2*(T-s)
          - A^2/12*(1-q)^2 + (A^2-a^2)/12*q^2 := by
 rw [h]
 linarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hs)]
theorem tent (A a x u v : ℝ) (h : u*A = A-x)
 (g : v*A = A-a) : a*u - x*v = a-x := by
 by_cases hA : A = 0
 · simp [hA] at h g
   rw [h,g]; ring
 apply mul_right_cancel₀ hA
 calc
  _ = a*(u*A)-x*(v*A) := by ring
  _ = _ := by rw [h,g]; ring
#print axioms truncation
#print axioms negative
#print axioms cancel
#print axioms tent
end Width
