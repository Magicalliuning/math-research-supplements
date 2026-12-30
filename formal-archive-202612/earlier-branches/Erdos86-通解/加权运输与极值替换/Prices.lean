import Mathlib.Tactic

/-! Finite inputs to the priced replacement argument. No imported conjecture. -/
namespace E86Prices
noncomputable section
open Finset

/-- A nonpositive sum of two signs implies the two domination tests. -/
theorem dominate (a b : ℤ) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (h : a+b ≤ 0) : (a=1 → b= -1) ∧ (b=1 → a= -1) := by omega

def draw (p n t : ℝ) : ℤ :=
  if t < p then 1 else if 1 - n < t then -1 else 0

/-- Complementary thresholds preserve a protected opposite pair, even at ties. -/
theorem complementary (p n q m t : ℝ)
    (ok₂ : q + m ≤ 1)
    (h₁ : p ≤ m) (h₂ : q ≤ n) :
    draw p n t + draw q m (1-t) ≤ 0 := by
  unfold draw
  split_ifs <;> first | omega | linarith

/-- A protected pair can be spoiled by clearing signs only in the stated cases. -/
theorem clearing (a b a' b' : ℤ) (old : a+b ≤ 0)
    (l : a'=a ∨ a'=0) (r : b'=b ∨ b'=0)
    (ha : -1 ≤ a) (hb : -1 ≤ b) (bad : 0 < a'+b') :
    (a= -1 ∧ a'=0 ∧ b=1 ∧ b'=1) ∨ (b= -1 ∧ b'=0 ∧ a=1 ∧ a'=1) := by
  omega

theorem scale (k areas edges r t : ℝ) (pos : 0 < edges)
    (sizes : 4*areas = (k-1)*edges)
    (bound : r*edges ≤ 4*areas*t) : r ≤ (k-1)*t := by
  apply le_of_mul_le_mul_right _ pos
  rw [sizes] at bound
  linarith

theorem cut (b u w price cost opt : ℝ)
    (repaired : b + price*u - w - cost ≤ opt) :
    price*u-w ≤ opt-b+cost := by linarith

/-- The exact price bound for comparing a hard arc cost with a posterior. -/
theorem posterior (d c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (1-c)*max d 0 ≤ max (d-c) 0 + c*(1-c) := by
  rcases le_total d 0 with hd|hd
  · rw [max_eq_right hd]
    nlinarith [le_max_right (d-c) (0:ℝ)]
  rw [max_eq_left hd]
  rcases le_total d c with h|h
  · nlinarith only [le_max_right (d-c) (0:ℝ),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc')]
  · nlinarith only [le_max_left (d-c) (0:ℝ), mul_nonneg hc (sub_nonneg.mpr h)]

/-- The bound from transporting on one prescribed collection of finite arcs. -/
theorem posterior_sum {I : Type*} [Fintype I] (w d c : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1) :
    ∑ i, w i*((1-c i)*max (d i) 0) ≤
      (∑ i, w i*max (d i-c i) 0) + ∑ i, w i*(c i*(1-c i)) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (posterior _ _ (hc i) (hc' i)) (hw i)

theorem projected_cost (x shortage budget unknown variance cap dual : ℝ)
    (hl : 0 ≤ cap) (h : x ≤ budget+cap*unknown)
    (h' : unknown ≤ dual+variance) (hc : shortage = x-cap*dual) :
    shortage ≤ budget+cap*variance := by
  linarith only [hc, h, mul_le_mul_of_nonneg_left h' hl]

theorem margins (neg pos price mass loss err : ℝ)
    (cost : loss=price*neg-mass+err) :
    pos-mass+err=pos-price*neg+loss := by linarith

theorem strict_budget (p n price : ℝ) (h : 1 < price) (hp : 0 < p-price*n)
    (hn : 0 ≤ n) : n < p := by nlinarith

end
end E86Prices

#print axioms E86Prices.dominate
#print axioms E86Prices.complementary
#print axioms E86Prices.clearing
#print axioms E86Prices.scale
#print axioms E86Prices.cut
#print axioms E86Prices.posterior
#print axioms E86Prices.posterior_sum
#print axioms E86Prices.projected_cost
#print axioms E86Prices.margins
#print axioms E86Prices.strict_budget
