import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

namespace CAInner

variable {K : Type*} [Field K]

theorem directionMinor (a b c d w : K)
    (h : a+b*w=0) (k : c+d*w=0) : a*d-c*b=0 := by
  linear_combination d*h-b*k

theorem directionTransfer (a b c d w : K)
    (h : a+b*w=0) (hm : a*d-c*b=0) (hb : b ≠ 0) :
    c+d*w=0 := by
  apply mul_left_cancel₀ hb
  linear_combination d*h-hm

theorem cubicNecessity (a b t w : K)
    (h : a+b*w=0) (k : w^3+t*w=0) :
    a*(a^2+t*b^2)=0 := by
  rw [show a = -b*w by linear_combination h]
  linear_combination -b^3*k

theorem cubicSufficiency (a b t : K) (hb : b ≠ 0)
    (h : a*(a^2+t*b^2)=0) :
    (-a/b)^3+t*(-a/b)=0 := by
  field_simp
  linear_combination -h

theorem sexticNecessity (a b t w : K)
    (h : a+b*w=0) (k : w^6+t*w=0) :
    a*(-a^5+t*b^5)=0 := by
  rw [show a = -b*w by linear_combination h]
  linear_combination -b^6*k

theorem sexticSufficiency (a b t : K) (hb : b ≠ 0)
    (h : a*(-a^5+t*b^5)=0) :
    (-a/b)^6+t*(-a/b)=0 := by
  field_simp
  linear_combination -h

theorem cubicRestriction (a b c t z : K) (k : z^3+t*z=0) :
    a + b*z + c*z^3 = a + (b-t*c)*z := by
  linear_combination c*k

theorem frobeniusTransfer (t z : K) (k : z^6+t*z=0) :
    (z^3)^6+t^3*z^3=0 := by
  rw [show (z^3)^6 = (z^6)^3 by ring,
    show z^6 = -(t*z) by linear_combination k]
  ring

theorem normalizeCorrection (F D a b : K) (hd : D ≠ 0)
    (h : F+D*a=0) (k : F+D*b=0) : a=b := by
  apply mul_left_cancel₀ hd
  linear_combination h-k

theorem descentConstant (t z : K) (h : t ≠ 0) (hc : (3:K)=0) :
    (3:K)*z^2+t ≠ 0 := by simpa only [hc,zero_mul,zero_add] using h

theorem crossCancellation (a b e f g : K) (h : e+a*f+b*g=0)
    (hn : a*f ≠ 0) : e ≠ 0 ∨ b*g ≠ 0 := by
  by_cases he : e=0
  · right
    intro hk
    apply hn
    linear_combination h-he-hk
  · exact Or.inl he

theorem coarseGap (H : ℚ) (hh : 27 ≤ H) :
    2 + (2*H/3-10)/2 < 1 + (H-10)/2 ∧
    5 < (H-1)/2 := by
  exact ⟨by linarith, by linarith⟩

theorem termGap (m : ℚ) (hm : 2 ≤ m) : 3/2 < m ∧ 3/5 < m :=
  ⟨by linarith, by linarith⟩

#print axioms directionMinor
#print axioms directionTransfer
#print axioms cubicNecessity
#print axioms cubicSufficiency
#print axioms sexticNecessity
#print axioms sexticSufficiency
#print axioms cubicRestriction
#print axioms frobeniusTransfer
#print axioms normalizeCorrection
#print axioms descentConstant
#print axioms crossCancellation
#print axioms coarseGap
#print axioms termGap
end CAInner
