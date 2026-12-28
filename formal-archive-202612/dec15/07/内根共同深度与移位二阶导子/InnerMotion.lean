import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace InnerMotion

variable {K : Type*} [Field K]

theorem shiftedProduct (x y x₁ y₁ x₂ y₂ : K) :
    (x₂*y+2*x₁*y₁+x*y₂)-(x₁*y+x*y₁) =
    (x₂-x₁)*y+2*x₁*y₁+x*(y₂-y₁) := by ring

theorem shiftedLead (a c : K) :
    (1-a)^2*c-(1-a)*c=(1-a)*(-a)*c := by ring

theorem leadingNonzero (a c : K) (ha : a ≠ 0) (hb : a ≠ 1) (hc : c ≠ 0) :
    (1-a)^2*c-(1-a)*c ≠ 0 := by
  rw [shiftedLead]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) (neg_ne_zero.mpr ha)) hc

theorem shiftFloor (E N β a : ℝ) (h : N ≤ E) (h₁ : 0 < a) :
    N+β < min (a+E+β) (N+1+β) := by
  exact lt_min (by linarith) (by linarith)

theorem eliminate (a b x y x' y' r r' : K) (hx : x ≠ 0)
    (h : a*x+b*y=r) (j : a*x'+b*y'=r') :
    r' - r*(x'/x) = b*(y'-(y/x)*x') := by
  field_simp
  linear_combination x'*h - x*j

theorem weightBound (s m n h f ρ : ℝ)
    (hs : 0 < s) (hh : f < h) (he : 1+(n-m)*s < ρ)
    (hw : (h-f)*s + min ρ ((n-f)*s) ≤ (n-f)*s) :
    ρ ≤ (n-h)*s ∧ 1 < (m-h)*s := by
  have hp : 0 < (h-f)*s := mul_pos (sub_pos.mpr hh) hs
  rcases le_total ρ ((n-f)*s) with h₁|h₁
  · rw [min_eq_left h₁] at hw
    constructor <;> nlinarith
  · rw [min_eq_right h₁] at hw
    linarith

theorem pickOrder (s m t j n d : ℝ)
    (hs : 0 < s) (h : (m-t)*s < 1) (hj : j ≤ m) (hd : 1 ≤ d) :
    1+(n-t)*s < 1+(n-j)*s+d := by nlinarith

theorem sharpDepth (s n h t : ℝ) :
    1+(n-t)*s ≤ (n-h)*s ↔ 1 ≤ (t-h)*s := by constructor <;> intro h₀ <;> nlinarith

theorem narrowDepth (s m t h : ℝ) (hs : 0 < s) (h₁ : m-t < t-h)
    (h₂ : 1 ≤ (m-t)*s) : 1 < (t-h)*s := by nlinarith

theorem alignment (g h G H x y : K) (hg : g ≠ 0)
    (hk : g*G+h*H=0) (hr : y=(h/g)*x) :
    x*G+y*H=0 := by
  rw [hr]
  field_simp
  linear_combination x * hk

theorem columns (a b x y : K) (ha : a ≠ 0) (he : a*x+b*y=0) :
    x=-(b/a)*y := by
  field_simp
  linear_combination he

theorem pickBelow (s m t j n d : ℝ)
    (hs : 0 < s) (h : (m-t)*s ≤ 1) (hj : j < m) (hd : 1 ≤ d) :
    1+(n-t)*s < 1+(n-j)*s+d := by
  nlinarith [mul_pos (sub_pos.mpr hj) hs]

theorem pickLocal (s t j n d : ℝ) (h : (j-t)*s < 1) (hd : 1 ≤ d) :
    1+(n-t)*s < 1+(n-j)*s+d := by nlinarith

theorem tieValue (s m t n d : ℝ)
    (he : 1+(n-t)*s = 1+(n-m)*s+d) : d=(m-t)*s := by nlinarith

theorem topCountercheck (s m t n : ℝ) (he : (m-t)*s=1) :
    ¬ 1+(n-t)*s < 1+(n-m)*s+1 := by nlinarith

theorem nonvanishing (v w x y : K) (hv : v ≠ 0) (hx : x ≠ 0)
    (h : v*x+w*y=0) : w ≠ 0 := by
  intro he
  rw [he,zero_mul,add_zero] at h
  exact mul_ne_zero hv hx h

end InnerMotion
#print axioms InnerMotion.shiftedProduct
#print axioms InnerMotion.shiftedLead
#print axioms InnerMotion.leadingNonzero
#print axioms InnerMotion.shiftFloor
#print axioms InnerMotion.eliminate
#print axioms InnerMotion.weightBound
#print axioms InnerMotion.pickOrder
#print axioms InnerMotion.sharpDepth
#print axioms InnerMotion.narrowDepth
#print axioms InnerMotion.alignment
#print axioms InnerMotion.columns
#print axioms InnerMotion.pickBelow
#print axioms InnerMotion.pickLocal
#print axioms InnerMotion.tieValue
#print axioms InnerMotion.topCountercheck
#print axioms InnerMotion.nonvanishing
