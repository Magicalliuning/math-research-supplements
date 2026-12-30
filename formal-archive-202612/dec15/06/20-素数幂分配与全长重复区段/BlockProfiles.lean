import Mathlib

/-! Local checks for the valuation profile and the half-degree criterion.
    This file does not prove the global sequence-field theorems or H1. -/
namespace A402459.BlockProfiles

open Polynomial

theorem allocation (d e l : ℝ) (h : d + e = l) :
    2 * min d e = l - |2*d-l| := by
  rcases le_total d e with h'|h'
  · rw [min_eq_left h', abs_of_nonpos (show 2*d-l ≤ 0 by linarith)]
    linarith
  · rw [min_eq_right h', abs_of_nonneg (show 0 ≤ 2*d-l by linarith)]
    linarith

theorem threshold (j t c v ψ q x : ℝ) (ht : 0 < t)
    (hv : v ≥ q + t*c) (hc : c ≥ ψ - (j/t)*x) :
    q + t*ψ ≤ v + j*x := by
  have hz : t*(j/t) = j := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc ht.le, congrArg (fun y => y*x) hz]

theorem precisionLoss (j t u v : ℝ) (hj : |j| ≤ t) :
    j*u - t*|u-v| ≤ j*v := by
  have h : j*(u-v) ≤ t*|u-v| := calc
    _ ≤ |j*(u-v)| := le_abs_self _
    _ = |j| * |u-v| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  linarith

theorem symmetricBox (t d : ℝ) :
    (t+1)^2 - (t-d+1)^2 = 2*d*t + (2*d-d^2) := by ring

theorem asymmetricBox (t d : ℝ) :
    (t+1)^2 - (t-d+1)*(t-d+2) =
       (2*d-1)*t + (-d^2+3*d-1) := by ring

theorem averagedRounding (a b T k h e W : ℝ)
    (h0 : 0 ≤ -b*W + (T+1)*a - (T+1-k)*b - (a-b)*(T+1/2-h*e)) :
    b*(W-k) ≤ (a-b)*(1/2+h*e) := by linarith

theorem residueDifference {R : Type*} [CommRing R] (a b x y t p : R)
    (hx : p ∣ x - t*a) (hy : p ∣ y - t*b) :
    p ∣ x*b - y*a := by
  convert dvd_sub (dvd_mul_of_dvd_left hx b) (dvd_mul_of_dvd_left hy a) using 1
  ring

theorem halfDegree {K : Type*} [Field K]
    {a b x y p t : K[X]} (hx : x.natDegree ≤ a.natDegree)
    (hy : y.natDegree ≤ b.natDegree)
    (ht : a.natDegree + b.natDegree < p.natDegree)
    (h1 : p ∣ x - t*a) (h2 : p ∣ y - t*b) :
    x*b = y*a := by
  have hd := residueDifference a b x y t p h1 h2
  by_contra hn
  have hl := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  have hu := natDegree_sub_le (x*b) (y*a)
  have h3 := natDegree_mul_le (p := x) (q := b)
  have h4 := natDegree_mul_le (p := y) (q := a)
  omega

theorem gridThreshold (m a b : ℤ) (h : a+b=m) :
    0 < max 0 (a-b+1) ↔ m ≤ 2*a := by omega

theorem gridDimensions (m a b : ℤ) (h : a+b=m) :
    m-1-max 0 (a-b+1) = min (m-1) (2*b-2) ∧
    m-2-a+b = 2*b-2 := by omega

theorem poleMass (u c : ℝ) (hu : u ≤ 1)
    (hc : c ≤ -1) (h : 0 ≤ c+u) : c = -1 ∧ u = 1 := by
  constructor <;> linarith

theorem quadraticCost (u : ℝ) : 2 * max u 0 = |u| + u := by
  rcases le_total u 0 with h|h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

#print axioms allocation
#print axioms threshold
#print axioms precisionLoss
#print axioms symmetricBox
#print axioms asymmetricBox
#print axioms averagedRounding
#print axioms residueDifference
#print axioms halfDegree
#print axioms gridThreshold
#print axioms gridDimensions
#print axioms poleMass
#print axioms quadraticCost

end A402459.BlockProfiles
