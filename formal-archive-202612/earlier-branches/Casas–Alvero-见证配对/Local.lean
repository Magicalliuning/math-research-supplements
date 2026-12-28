import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CAPairs

-- Exact Boolean content of (9)-(10) after reduction to the residue field.
def lastBit (a x y v : Bool) : Bool :=
  v && (a ^^ (x && !a) ^^ (y && !a))

theorem oppositePairs :
    ∀ a x y v : Bool, lastBit a x y v = (!a) ↔
      (v = (!a) ∧ (a = false → x ≠ y)) := by decide

-- The endpoint elimination before reducing coefficients modulo 8.
theorem endpoint {R : Type*} [CommRing R] (a b c f g k l : R) :
    1 + 4*a + 2*b + 4*c + 7*(-1-4*a-6*b-4*c) + 4*f + 4*g + 2*k + 4*l =
    2*(1+k+2*(f+g+l)) - 8*(1+3*a+5*b+3*c) := by ring

-- Expand the full surviving terms of the row at w_2.
theorem rowExpansion {R : Type*} [CommRing R] (x a f g l : R) :
    (1+x)^10-1-2*a*(1+x)^9-2*(1+x)^6+2*f*((1+x)^4-1)+2*g*x-2*l =
    x^2+2*((1+a+g)*x+1+a+l)
    +4*(-a-1-l+(2-5*a-3+2*f)*x+(11-18*a-7+3*f)*x^2)
    +x^3*(120-168*a-40+8*f+(210-252*a-30+2*f)*x+(252-252*a-12)*x^2+
        (210-168*a-2)*x^3+(120-72*a)*x^4+(45-18*a)*x^5+(10-2*a)*x^6+x^7)
    - 2*x^2 := by ring

-- If V is high then V^2 = 1 in the quotient ring.
theorem lastRow {R : Type*} [CommRing R] (v a b c : R)
    (two : (2:R) = 0) (hi : v^2 = 1) :
    v^11+a*v^10+b*v^8+c*v^2+v = a+b+c := by
  rw [show v^11 = (v^2)^5*v by ring,show v^10 = (v^2)^5 by ring,
      show v^8 = (v^2)^4 by ring,hi]
  linear_combination v*two

theorem firstGap (t : ℚ) (ht : 0 < t) (hs : t < 2/3) :
    4*t < 2+t ∧ 4*t < 1+2*t+2*t ∧ 4*t < 3 := by
  constructor
  · linarith
  constructor <;> linarith

theorem branchAGap (u : ℚ) (l : 2/3 < u) (r : u < 2) :
    2+u < 4*u ∧ 2+u < 3+u/2 ∧ 2+u < 1+4/3+2*u ∧ 2+u < 4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem branchBMinimum (t : ℚ) (r : t < 6/7) :
    4*t < 3+t/2 ∧ 4*t < 2+2*t ∧ 4*t < 4 := by
  constructor
  · linarith
  constructor <;> linarith

theorem branchBGap (t u : ℚ) (l : 6/7 ≤ t) (s : t < u) (r : u < 1) :
    7*t/2+u/2 < 4*u ∧ 7*t/2+u/2 < 2+t+u ∧ 4*u < 1+2*t+2*u ∧ 4*u < 4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem lowSeparation (t : ℚ) (l : 6/7 ≤ t) (r : t < 1) :
    1/6 < 3*(1/6:ℚ) ∧ 3*(1/6:ℚ) < 2*t-1 ∧ 2*t-1 < t := by
  constructor
  · linarith
  constructor <;> linarith

theorem centralWeight (t : ℚ) : 2+2*t = 3+t/3 ↔ t=3/5 := by
  constructor <;> intro h <;> linarith

theorem satelliteWeight (t : ℚ) : 16/7+t=3+t/3 ↔ t=15/14 := by
  constructor <;> intro h <;> linarith

theorem missingRow {R : Type*} [CommRing R] (k b n : R) :
    (7+8*k)-1-(2+8*n)*(1+4*b) = 4+8*(k-b-n-4*n*b) := by ring

theorem exactSupport {R : Type*} [CommRing R] (a b c d n : R)
    (h : a*d=b*n) (hk : c=a-1-b*(n-1)) :
    1-a+b*(n-1)+c=0 ∧ b-a*d+b*(n-1)=0 := by
  constructor
  · linear_combination hk
  · linear_combination -h

#print axioms oppositePairs
#print axioms endpoint
#print axioms rowExpansion
#print axioms lastRow
#print axioms firstGap
#print axioms branchAGap
#print axioms branchBMinimum
#print axioms branchBGap
#print axioms lowSeparation
#print axioms centralWeight
#print axioms satelliteWeight
#print axioms missingRow
#print axioms exactSupport
end CAPairs
