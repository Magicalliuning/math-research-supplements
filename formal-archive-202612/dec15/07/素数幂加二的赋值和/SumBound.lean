import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace SumBound
variable {R : Type} [CommRing R]

theorem lowCancellation (q c : R) :
    2*(1-(q+2)*c)+(q+2)*(q+1)*(2*c-1) =
      q*(2*(q+2)*c-(q+3)) := by ring

theorem termThree (x : R) :
    x^3-3*x+2=(x-1)^2*(x+2) := by ring

theorem termMinus (x : R) :
    x^3-3*x-2=(x+1)^2*(x-2) := by ring

theorem termFive (x u v : R) (h : x^2=1) :
    x^5-10*x^3+10*u*x^2+5*v*x=(5*v-9)*x+10*u := by
  linear_combination (x^3-9*x+10*u)*h

theorem highCoeffs (u v b₁ b₂ b₃ b₄ : R) :
    (b₄+u*b₃+v*b₂) - (b₃+u*b₂+v*b₁)*u =
    b₄ + (v-u^2)*b₂ - u*v*b₁ := by ring

theorem Achoices (u v : ℤ) (hu : u=0 ∨ u= -1)
    (hv : v=0 ∨ v= -3-4*u) :
    6+4*u-v=6 ∨ 6+4*u-v=9 ∨ 6+4*u-v=2 ∨ 6+4*u-v=1 := by
  omega

def remB (u v : ℤ) := -18+4*u-v
def fifth (u v x : ℤ) := (5*v-9)*x+10*u

theorem Bchoices (u v : ℤ) (hu : u=0 ∨ u=2 ∨ u= -2)
    (hv : v=0 ∨ v=5-4*u ∨ v=5+4*u) :
    remB u v = -18 ∨ remB u v = -23 ∨ remB u v = -10 ∨
    remB u v = -7 ∨ remB u v = -26 ∨ remB u v = -39 := by
  unfold remB
  omega

theorem Bfive (u v x : ℤ) (hu : u=0 ∨ u=2 ∨ u= -2)
    (hv : v=0 ∨ v=5-4*u ∨ v=5+4*u) (hx : x=1 ∨ x= -1) :
    Nat.gcd (remB u v).natAbs (fifth u v x).natAbs ∣ 9 := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    rcases hx with rfl|rfl <;> decide

theorem pairDepth (a x y : ℚ) (ha : 2 ≤ a) (hs : a<x+y)
    (hx : x=y ∨ a≤x) : 1<x := by
  rcases hx with h|h <;> linarith

theorem tripleDepth (a x y z : ℚ) (ha : 3 ≤ a) (hs : a<x+y+z)
    (hx : x=y ∨ a≤x) (hy : y=z ∨ a≤x+y) : 1<x := by
  rcases hx with h|h <;> rcases hy with t|t <;> linarith
end SumBound

#print axioms SumBound.lowCancellation
#print axioms SumBound.termThree
#print axioms SumBound.termMinus
#print axioms SumBound.termFive
#print axioms SumBound.highCoeffs
#print axioms SumBound.Achoices
#print axioms SumBound.Bchoices
#print axioms SumBound.Bfive
#print axioms SumBound.pairDepth
#print axioms SumBound.tripleDepth
