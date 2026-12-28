import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Knee

theorem first (m : ℝ) (h : 1+m^2 ≤ 3*(27/64+814/1000*m)) :
    m < 256/100 := by nlinarith [sq_nonneg (m-256/100)]

theorem clamp (m w : ℝ) (hm : 0 ≤ m) (he : (1+16/100*m)*w = m) :
    (w ≤ 99/100 → m < 12/10) ∧ (w ≤ 73/100 → m < 85/100) := by
  constructor <;> intro hw <;> nlinarith

theorem tangent (s u : ℝ) (hs : 0 ≤ s) :
    s^2 - 2*s*u ≤ (max 0 (s-u))^2 := by
  rcases le_total s u with h|h
  · rw [max_eq_left (by linarith : s-u ≤ 0)]
    nlinarith
  · rw [max_eq_right (by linarith : 0 ≤ s-u)]
    nlinarith [sq_nonneg u]

theorem simplify (d p w x a : ℝ) (h : p*(d-1) = w) :
    p*(1+x)+w*x - a = p*(1+d*x)-a ∧
    2*p*(1+x)+2*w*x = 2*p*(1+d*x) := by
  rw [← h]
  constructor <;> ring

theorem pair (y z i : ℝ) (hz : 0 ≤ z) (hu : z ≤ 17/64)
    (h : y*(16/81+4*z/27) ≤ 416/1000*(16/81)-i) (hi : 14*z/100 ≤ i) :
    y ≤ 416/1000-8*z/10 := by
  apply le_of_mul_le_mul_right _ (show 0 < 16/81+4*z/27 by linarith)
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hu)]

theorem trade (c y d w : ℝ) (hc : 28/100 ≤ c) (hc' : c ≤ 1)
    (hy : 0 ≤ y) (hy2 : y^2+c^2=1) (hd : 1 ≤ d)
    (hw : w ≤ 416/1000-8/10*(d-1)) :
    (d-1)*(1-c)+y*(w-416/1000) ≤ 0 := by
  have h : 1-c ≤ 8/10*y := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc'),
      mul_pos (sub_pos.mpr he) (show 0 < 1-c+8/10*y by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hw hy,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd)]

theorem rotate (m t d b w l : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hw : 0 ≤ w) (hd : 1 ≤ d) (h : t=d-l) (ht : t < 1) (hl : l ≤ b*w)
    (he : m^2=(1+b^2)*(w^2+l^2)) :
    5/2*(1-t) ≤ m ∧ w ≤ m := by
  have h1 : 0 < l := by linarith
  have h2 : 2*l ≤ w := by nlinarith
  have h3 : m^2 ≥ (w+b*l)^2 := by nlinarith [sq_nonneg (b*w-l)]
  have h4 : w + b*l ≤ m := by nlinarith
  have h5 : 5/2*l ≤ w+b*l := by
    have hh : (1/2-b)*2*l ≤ (1/2-b)*w :=
      by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1/2-b by linarith)]
    nlinarith
  constructor <;> nlinarith

theorem cone (m t d b w l : ℝ) (hb : b ≤ 1/2) (ht : t < 1) (hw : 0 ≤ w)
    (hl : l ≤ b*w) (he : t=d-l) (hm : w ≤ m) (hm' : m ≤ 247/1000) :
    d ≤ 1124/1000 := by nlinarith
theorem shear (d l b w : ℝ) :
    -d - (d-l)*(-1) = -l ∧
    ((-1)*(-l)+(-l+l))*(1+b^2) = l*(1+b^2) ∧
    (1+b^2)*(w^2+l^2) - (w+b*l)^2 = (b*w-l)^2 := by
  constructor
  · ring
  constructor <;> ring

theorem splitTilt (m l w b : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hl : l ≤ b*w) (hh : m ≤ 26/100)
    (h : m^2=(1+b^2)*(w^2+l^2)) :
    (b ≤ 3/8 → 3*l ≤ m) ∧ (3/8 ≤ b → w ≤ 247/1000) := by
  have h1 : 0 ≤ (b*w-l)^2 := sq_nonneg _
  have h2 : w+b*l ≤ m := by nlinarith
  constructor
  · intro hs
    have he := mul_le_mul_of_nonneg_right hs hw
    nlinarith [mul_nonneg (show 0 ≤ 3-b by linarith) (show 0 ≤ b*w-l by linarith),
      mul_nonneg (show 0 ≤ 3/8-b by linarith) (show 0 ≤ (21/8-b)*w by nlinarith)]
  · intro hs
    have hb' : 0 ≤ b^2-(3/8)^2 := by nlinarith
    have h3 : (1+(3/8)^2)*w^2 ≤ m^2 := by
      nlinarith [mul_nonneg hb' (sq_nonneg w), sq_nonneg (b*l), sq_nonneg l]
    nlinarith
#print axioms shear
#print axioms splitTilt
#print axioms first
#print axioms clamp
#print axioms tangent
#print axioms simplify
#print axioms pair
#print axioms trade
#print axioms rotate
#print axioms cone
end Knee
