import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An elementary bound over a wider range of Schmidt ratios. The input
inequalities are a subset of the arm and corner inequalities in a22886,
Section 5. The estimate is deliberately coarse and needs no tables. -/
noncomputable section
namespace Qutrit.WideResidual

theorem coefficient {x : ℝ} (hx : 1/16 ≤ x) (hx' : x ≤ 2) :
    (1+2*x)*(1+x)^2 ≤ 24*x := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have h₂ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')
  linarith only [h₁,h₂,hx]

theorem loss_square {g s u : ℝ} (hg : g^2 ≤ 2) :
    -(2*g*u)*(1+g^2)*s - g^2*(2+g^2)*s^2 ≤ 5*u^2 := by
  have hh : (1+g^2)^2 ≤ 9 := by nlinarith [sq_nonneg g]
  have hu := mul_le_mul_of_nonneg_right hh (sq_nonneg u)
  have hs := sq_nonneg (2*g*s + (1+g^2)*u)
  have he := sq_nonneg (g^2*s)
  linarith only [hu,hs,he,sq_nonneg u]

theorem joint_square {g h t r : ℝ} (hg : 1/4 ≤ g) (hg' : g^2 ≤ 2)
    (hh : 0 ≤ h) (hl : 2*g*h ≤ t) (ht : t ≤ (1+g^2)*r) :
    2*h^2 + t^2 ≤ 12*r^2 := by
  have hg0 : 0 < g := by linarith
  have h₂ : 1/16 ≤ g^2 := by nlinarith
  have ht0 := (show 0 ≤ 2*g*h by positivity).trans hl
  have h1 := pow_le_pow_left₀ (show 0 ≤ 2*g*h by positivity) hl 2
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2)
    (show 0 ≤ 1+2*g^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (coefficient h₂ hg') (sq_nonneg r)
  apply le_of_mul_le_mul_left _ (show 0 < 2*g^2 by positivity)
  linarith only [h1,h2,h3]

theorem wide {g b s u h j S K T : ℝ}
    (hg : 1/4 ≤ g) (hg' : g^2 ≤ 2) (hb : 0 ≤ b) (hs : s ≤ T-b)
    (hu : 0 ≤ u) (hub : 2*u ≤ b) (hh : 0 ≤ h)
    (hT : 2*g*h ≤ T-b + g^2*s + 2*g*u)
    (hj : j ≤ b*(T-b + g^2*s + 2*g*u + 2*g*h))
    (hS : S ≤ (T-b + g^2*s + 2*g*u)^2 - 2*g*u*(1+g^2)*s - g^2*(2+g^2)*s^2)
    (hK : K ≤ b^2 + 2*(h^2-u^2) + 2*j + S) :
    K + b^2 ≤ 12*T^2 := by
  let t := T-b + g^2*s + 2*g*u
  let r := T-b/2
  have hg0 : 0 < g := by linarith
  have ht : t ≤ (1+g^2)*r := by
    have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg g)
    have h₂ := mul_le_mul_of_nonneg_left hub hg0.le
    have h₃ := mul_nonneg hb (sq_nonneg (g-1))
    unfold t r
    linarith only [h₁,h₂,h₃]
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 2*g*h by positivity).trans (hT.trans ht)) (by positivity)
  have hmid : t ≤ 3*r := ht.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hj' : j ≤ 6*b*r := by
    change j ≤ b*(t + 2*g*h) at hj
    change 2*g*h ≤ t at hT
    linarith only [hj,mul_le_mul_of_nonneg_left
      (show t+2*g*h ≤ 6*r by linarith only [hT,hmid]) hb]
  have hS' : S ≤ t^2 + 5*u^2 := by
    unfold t
    linarith only [hS,loss_square (s := s) (u := u) hg']
  have h₂ := joint_square (r := r) hg hg' hh hT ht
  change 2*h^2+t^2 ≤ 12*r^2 at h₂
  have hu' : 4*u^2 ≤ b^2 := by nlinarith only [hu,hub]
  unfold r at hj' h₂
  linarith only [hK,hS',hj',h₂,hu',sq_nonneg u]

#print axioms coefficient
#print axioms loss_square
#print axioms joint_square
#print axioms wide
end Qutrit.WideResidual
