import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

namespace CAWeighted

theorem removeMonic (n m d δ g u v : ℚ)
    (h : g+(n-d)*δ ≤ (n-m)*δ-u-v) :
    g+u+v ≤ (d-m)*δ := by linarith

theorem maximal (g c D δ : ℚ) (hg : 0≤g) (hc : 0≤c) (e : δ=0)
    (h : g+c≤D*δ) : g=0 ∧ c=0 := by
  rw [e,mul_zero] at h
  constructor <;> linarith

theorem leading (a b c e : ℤ) (h : e = a^2-b-c) :
    e-a*a+b = -c ∧ -a*e+a*b = -a^3+2*a*b+a*c := by
  rw [h]
  constructor <;> ring

theorem singletonValue (M a u : ℤ) (h : a=M*u) (m : ℕ) :
    M*a^3*a^m*(a-a*(1+u))*(a-(a+1)) = a^(m+5) := by
  rw [h,pow_add]
  ring

theorem weightedEquality (w e : ℕ) :
    w+((w+e)+e)+0=2*(w+e) := by omega

theorem hBounds (a b c l : ℚ) (ha : 1≤a) (hA : a≤11/10)
    (hb : 0≤b) (hB : b≤1/20) (hc : 0≤c) (hC : c≤1/100)
    (hl : 0≤l) (hL : l≤1/100) :
    9/10 < a^2-b-l ∧ -2 < -a^3+2*a*b+a*l-c ∧ -a^3+2*a*b+a*l-c < -1/2 := by
  have lo : 1 ≤ a^3 := by nlinarith [mul_nonneg (by linarith : 0≤a-1) (sq_nonneg a)]
  have hi : a^3 ≤ (11/10:ℚ)^3 := by
    nlinarith [mul_nonneg (by linarith : 0≤11/10-a) (sq_nonneg a)]
  have hp : 0 ≤ a := by linarith
  constructor
  · nlinarith
  constructor
  · linarith [mul_nonneg hp hb, mul_nonneg hp hl]
  · nlinarith [mul_nonneg (by linarith : 0≤11/10-a) hb,
      mul_nonneg (by linarith : 0≤11/10-a) hl]

theorem smallRegion (M N x : ℚ) (hn : M≤N)
    (hx : 0≤x) (h : 512*N*x≤1) : 4*M*x<1/2 := by
  nlinarith

theorem largeRegion (M x : ℚ) (hm : 35≤M) (hx : 1/10≤x) : 2<M*x := by
  nlinarith

#print axioms removeMonic
#print axioms maximal
#print axioms leading
#print axioms singletonValue
#print axioms weightedEquality
#print axioms hBounds
#print axioms smallRegion
#print axioms largeRegion
end CAWeighted
