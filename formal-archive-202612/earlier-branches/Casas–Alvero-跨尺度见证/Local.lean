import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CAOrders

-- Early reduction of the polynomial in the integer order, with denominators cleared.
theorem indexFactor {R : Type*} [CommRing R] (x : R) :
    72 - 72*x + 36*x*(x-1) - 12*x*(x-1)*(x-2)
      + 4*x*(x-1)*(x-2)*(x-3) - x*(x-1)*(x-2)*(x-3)*(x-4) =
    -(x-1)*(x-2)^2*(x-3)*(x-6) := by ring

theorem seventhTerm {R : Type*} [CommRing R] (x : R) :
    x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(x-6) =
      ((x-1)*(x-2)*(x-3)*(x-6))*(x*(x-4)*(x-5)) := by ring

theorem correctionAtTwo {R : Type*} [CommRing R] (x : R) :
    x*(x-4)*(x-5) - 12 = (x-2)*(x^2-7*x+6) := by ring

theorem noOtherIndex {K : Type*} [Field K] (x : K)
    (h : (x-1)*(x-2)^2*(x-3)*(x-6)=0) :
    x=1 ∨ x=2 ∨ x=3 ∨ x=6 := by
  simp only [mul_eq_zero,sq,sub_eq_zero] at h
  rcases h with (((a|(b|b))|c)|d)
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl c))
  · exact Or.inr (Or.inr (Or.inr d))

theorem tailLoss (h s t : ℚ) (hh : 14 ≤ h) (hs : 1 ≤ s) (ht : s/6 < t) :
    s + (h-2)/12 + 2*t < h*t := by
  have p := mul_pos (show 0 < h-2 by linarith) (sub_pos.mpr ht)
  have q := mul_nonneg (show 0 ≤ h-8 by linarith) (sub_nonneg.mpr hs)
  linarith

theorem tailSmall (h s t : ℚ) (hh : 8 ≤ h) (hs : 1 ≤ s) (ht : s/6 < t) :
    s + 2*t < h*t := by
  have p := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ t by linarith)
  linarith

theorem sixBound (s t : ℚ) (h : s/6 < t) : s < 6*t := by linarith

theorem uniqueLinearCorrection {K : Type*} [Field K] (v u u' : K)
    (hn : (2:K) ≠ 0) (h : v+2*u=0) (k : v+2*u'=0) : u=u' := by
  apply mul_left_cancel₀ hn
  linear_combination h-k

theorem cubicSeries (a z : ℚ) : 3*(a+z)-2*a = a+3*z := by ring

theorem resonanceOne (n m k : ℚ) (hn : 9 ≤ n) (hm : m ≤ 2)
    (hk : 7*k=18*n-6) : m*n+3 < k := by
  have p := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ n by linarith)
  linarith

theorem resonanceThree (n k : ℚ) (hn : 243 ≤ n) (hk : 7*k=18*n-6)
    (he : 2*k+3 = 9+27+243) : False := by linarith

theorem highOpposites {K : Type*} [Field K] (x y a : K) (ha : a ≠ 0)
    (ht : (2:K) ≠ 0) (hx : x=0 ∨ x^7=a) (hy : y=0 ∨ y^7=a)
    (h : x+y=0) : x=0 ∧ y=0 := by
  rcases hx with hx|hx
  · exact ⟨hx, by simpa [hx] using h⟩
  rcases hy with hy|hy
  · exact ⟨by simpa [hy] using h, hy⟩
  have k : x = -y := by linear_combination h
  have c : (2:K)*a=0 := by
    rw [k,show (-y)^7 = -y^7 by ring] at hx
    linear_combination -hx-hy
  exact False.elim ((mul_ne_zero ht ha) c)

theorem directionWeights {R : Type*} [CommRing R] (x y : R)
    (h3 : (3:R)=0) (h : (0-x)+(y-x)=0) : x+y=0 := by
  linear_combination h+x*h3

#print axioms indexFactor
#print axioms seventhTerm
#print axioms correctionAtTwo
#print axioms noOtherIndex
#print axioms tailLoss
#print axioms tailSmall
#print axioms sixBound
#print axioms uniqueLinearCorrection
#print axioms cubicSeries
#print axioms resonanceOne
#print axioms resonanceThree
#print axioms highOpposites
#print axioms directionWeights
end CAOrders
