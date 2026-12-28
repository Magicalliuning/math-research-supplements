import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat

namespace CAThree

theorem incident (a b c d x : ℤ) (h : a+b*x=0) (k : c+d*x=0) :
    a*d-b*c=0 := by
  linear_combination d*h - b*k

theorem merged (a b : ℤ) :
    (1-a)*(1-b)-(-b)*(-a) = 1-a-b := by ring

theorem rowCases (a b c d x : ℤ) (h : a+b*x=0) (k : c+d*x=0) :
    b ≠ 0 ∨ d ≠ 0 ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=0) := by
  by_cases hb : b=0
  · by_cases hd : d=0
    · simp [hb,hd] at h k
      exact Or.inr (Or.inr ⟨h,hb,k,hd⟩)
    · exact Or.inr (Or.inl hd)
  · exact Or.inl hb

theorem bothRows (a b c d x : ℤ) (hb : b ≠ 0) (h : a+b*x=0)
    (e : a*d-b*c=0) : c+d*x=0 := by
  apply (mul_eq_zero.mp (show b*(c+d*x)=0 by linear_combination d*h-e)).resolve_left hb

theorem listSize (s t : ℤ) (h : 1≤t) (k : t<s) :
    (s-1)*t+(t-1)*s + 2*(s+t-2)^2*(s+t) ≤ 2*s^2+16*s^3 := by
  have hs : 0 ≤ s := by omega
  have hst : 0 ≤ s+t := by omega
  have hd : 0 ≤ s-t := by omega
  have hx : 0 ≤ 3*s+t-2 := by omega
  have he : 0 ≤ (s-t+2)*(3*s+t-2) := mul_nonneg (by omega) hx
  have hk : 0 ≤ 2*((s-t+2)*(3*s+t-2))*(s+t) :=
    mul_nonneg (mul_nonneg (by decide) he) hst
  have hm : 0 ≤ 8*s^2*(s-t) := mul_nonneg (by positivity) hd
  nlinarith [mul_nonneg hs hd]

theorem exponent (q p : ℤ) (h : 1≤q) (k : p+1≤8*q) :
    (2*q-1)*(p+1)<16*q^2 := by
  nlinarith [mul_nonneg (by omega : 0≤2*q-1) (by omega : 0≤8*q-(p+1))]

theorem heightInterval (n s t q L H : ℚ) (hq : 0 < q) (he : 0 ≤ n-t-s+1)
    (lo : 1 ≤ 16*q*H) (hi : (n-t-s+1)*H ≤ s*q*L) :
    n ≤ s+t-1+16*q^2*s*L := by
  nlinarith only [mul_le_mul_of_nonneg_left lo he,
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 16*q)]

#print axioms incident
#print axioms merged
#print axioms rowCases
#print axioms bothRows
#print axioms listSize
#print axioms exponent
#print axioms heightInterval
end CAThree
