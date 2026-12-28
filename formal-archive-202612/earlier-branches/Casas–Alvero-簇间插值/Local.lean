import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CASpheres

theorem composedRow (l k i : ℕ) (h : i ≤ k) :
    l.choose k * k.choose i = l.choose i * (l-i).choose (k-i) :=
  Nat.choose_mul h

theorem interpolationWeight (m r l : ℕ) (h : l ≤ r) :
    (m+r).choose (r-l) * (m+l).choose l =
    (m+r).choose r * r.choose l := by
  rw [Nat.choose_symm h |>.symm]
  rw [Nat.choose_mul (Nat.sub_le r l)]
  congr 2 <;> omega

theorem geometricWeight (d i l : ℕ) (hi : i ≤ d) (hl : l ≤ d-i) :
    d.choose l * (d-l).choose i = d.choose i * (d-i).choose l := by
  rw [← Nat.choose_symm (show l ≤ d by omega)]
  rw [Nat.choose_mul (show i ≤ d-l by omega)]
  rw [← Nat.choose_symm hl]
  congr 2
  omega

theorem openTransfer (m w cost shift : ℚ) (hw : m ≤ w) (hc : 0 ≤ cost)
    (hs : 0 < shift) : m < w + cost + shift := by linarith

theorem closedTransfer (m w cost shift : ℚ) (hw : m < w) (hc : 0 ≤ cost)
    (hs : 0 ≤ shift) : m < w + cost + shift := by linarith

theorem contactBound (v a b c e r l t u : ℚ)
    (geometric : a + l*t ≤ v) (weights : b+c=e)
    (minimal : v+b+(r-l)*u ≤ a+e+r*u) : l*(t-u) ≤ c := by
  linear_combination geometric + minimal - weights

theorem normalizedBound (v a b r l u : ℚ)
    (h : a ≤ v) (m : v+(r-l)*u ≤ b+r*u) : a ≤ b+l*u := by
  linear_combination h+m

theorem splitEquality (t u r w : ℚ) (h : r*t=w+r*u) (hr : r ≠ 0) :
    t-u=w/r := by
  apply (eq_div_iff hr).2
  linear_combination h

-- A quadratic with nonzero leading term cannot have three distinct roots.
theorem noThreeOnLine {K : Type*} [Field K] (a b c x y z : K)
    (ha : a ≠ 0) (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0)
    (hz : a*z^2+b*z+c=0) (hxy : x ≠ y) (hxz : x ≠ z) : y=z := by
  have xy : a*(x+y)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hx-hy
  have xz : a*(x+z)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz)
    linear_combination hx-hz
  apply mul_left_cancel₀ ha
  linear_combination xy-xz

theorem normLine {K : Type*} [Field K] (z v Z V t : K) :
    (z+v*t)*(Z+V*t)-1 = (v*V)*t^2+(z*V+v*Z)*t+(z*Z-1) := by ring

theorem pairIdentity {K : Type*} [CommRing K] (x a f : K) :
    x^2-2*a*x+f=(x-a)^2+f-a^2 := by ring

theorem ternaryThreshold (x r : ℚ) (hx : x < 31/35) (hr : r ≤ 5/3)
    (hp : 0 < r) : r*(x-2/7) < 1 := by
  have h := mul_lt_mul_of_pos_left hx hp
  linarith

theorem ternaryWide (x r : ℚ) (hx : x < 31/35) (hr : r < 2)
    (hp : 0 < r) : r*(x-2/7) < 2 := by
  have h := mul_lt_mul_of_pos_left hx hp
  linarith

theorem largeJump (p : ℚ) :
    p+p*(2*p-1)*(-2)+(2*p)*(-2)+(3*p-1)*p+3*p = -p*(p-1) := by ring

theorem solveExterior {K : Type*} [CommRing K] (N D : K) :
    (D-1)-(N-1)+(N-D)=0 ∧ N*(D-1)-D*(N-1)+(N-D)=0 := by
  constructor <;> ring

theorem contactScale (u t d i k delta gamma : ℚ)
    (hu : delta=(k-d)*u) (ht : gamma=(d-i)*(t-u)) :
    delta + d*u=k*u ∧ delta+gamma+(d-i)*u+i*t=delta+d*t := by
  constructor
  · linear_combination hu
  · linear_combination ht

#print axioms solveExterior
#print axioms contactScale
#print axioms composedRow
#print axioms interpolationWeight
#print axioms geometricWeight
#print axioms openTransfer
#print axioms closedTransfer
#print axioms contactBound
#print axioms normalizedBound
#print axioms splitEquality
#print axioms noThreeOnLine
#print axioms normLine
#print axioms pairIdentity
#print axioms ternaryThreshold
#print axioms ternaryWide
#print axioms largeJump
end CASpheres
