import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! The final sharp scalar step of Li–Wang W333, source ea453ba3.
This module does not assume a matrix implementation of the marginal bounds. -/
noncomputable section
namespace Qutrit.Cubic

def disc (a b : ℝ) := 8*(1-2*b)*(a-b)-(1+2*a-6*b)^2

theorem disc_concave (a b : ℝ) (ha : (1-b)/2 ≤ a) (ha' : a ≤ 1-2*b) :
    min (b*(8-25*b)) (-52*b^2+20*b-1) ≤ disc a b := by
  unfold disc
  let L := (1-b)/2
  let U := 1-2*b
  have hL : 8*(1-2*b)*(L-b)-(1+2*L-6*b)^2 = b*(8-25*b) := by unfold L; ring
  have hU : 8*(1-2*b)*(U-b)-(1+2*U-6*b)^2 = -52*b^2+20*b-1 := by unfold U; ring
  rcases le_total (8*(1-2*b)-4*(1+2*a-6*b)) 0 with h|h
  · apply le_trans (min_le_right ..)
    have hp : 0 ≤ U-a := sub_nonneg.mpr ha'
    linarith only [hU,mul_nonpos_of_nonneg_of_nonpos hp h,sq_nonneg (U-a)]
  · apply le_trans (min_le_left ..)
    have hp : 0 ≤ a-L := sub_nonneg.mpr ha
    linarith only [hL,mul_nonneg hp h,sq_nonneg (a-L)]

theorem disc_low {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/3)
    (ha : (1-b)/2 ≤ a) (ha' : a ≤ 1-2*b) : -1 ≤ disc a b := by
  refine le_trans (le_min ?_ ?_) (disc_concave a b ha ha')
  · nlinarith
  · nlinarith

theorem disc_middle {a b : ℝ} (hb : 3/50 ≤ b) (hb' : b ≤ 8/25)
    (ha : (1-b)/2 ≤ a) (ha' : a ≤ 1-2*b) : 0 ≤ disc a b := by
  refine le_trans (le_min ?_ ?_) (disc_concave a b ha ha')
  · nlinarith
  · nlinarith

def quadLoss (a b p q : ℝ) :=
  (1-2*b)*p^2+(1+2*a-6*b)*p*q+2*(a-b)*q^2

theorem square_id (a b p q : ℝ) :
    4*(1-2*b)*quadLoss a b p q =
    (2*(1-2*b)*p+(1+2*a-6*b)*q)^2+disc a b*q^2 := by
  unfold quadLoss disc
  ring

theorem scalar_gap {a b p q : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/3)
    (ha : (1-b)/2 ≤ a) (ha' : a ≤ 1-2*b)
    (hq : |q| ≤ b) (hq' : |q| ≤ 1/3-b) :
    0 ≤ (3/4-2*b)*(b-1/4)^2 + quadLoss a b p q := by
  have hL : 0 < 4*(1-2*b) := by linarith
  have hm := square_id a b p q
  have hsq := sq_nonneg (2*(1-2*b)*p+(1+2*a-6*b)*q)
  have hl : -q^2 ≤ 4*(1-2*b)*quadLoss a b p q := by
    linarith only [hm,hsq,mul_le_mul_of_nonneg_right (disc_low hb hb' ha ha') (sq_nonneg q)]
  rcases le_total b (3/50) with h|h
  · have h1 : (19/100)^2 ≤ (b-1/4)^2 := by nlinarith
    have h2 := mul_le_mul (show 63/100 ≤ 3/4-2*b by linarith) h1
      (by norm_num) (by linarith)
    have h3 := mul_le_mul (show 88/25 ≤ 4*(1-2*b) by linarith) h2
      (by norm_num) hL.le
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (hq.trans h) 2
    rw [sq_abs] at h4
    apply nonneg_of_mul_nonneg_right _ hL
    linarith
  rcases le_total b (8/25) with h'|h'
  · have hp := mul_nonneg (disc_middle h h' ha ha') (sq_nonneg q)
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (nonneg_of_mul_nonneg_right (by linarith only [hm,hsq,hp]) hL)
  · have h1 : (7/100)^2 ≤ (b-1/4)^2 := by nlinarith
    have h2 := mul_le_mul (show 1/12 ≤ 3/4-2*b by linarith) h1
      (by norm_num) (by linarith)
    have h3 := mul_le_mul (show 4/3 ≤ 4*(1-2*b) by linarith) h2
      (by norm_num) hL.le
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (hq'.trans (show 1/3-b ≤ 1/75 by linarith)) 2
    rw [sq_abs] at h4
    apply nonneg_of_mul_nonneg_right _ hL
    linarith

#print axioms scalar_gap
end Qutrit.Cubic

namespace Qutrit.Cubic

def sq3 (x y z : ℝ) := x^2+y^2+z^2
def cube3 (x y z : ℝ) := x^3+y^3+z^3
def lower (x y z u v w Δ : ℝ) :=
  y*sq3 u v w + (x-y)*(x^2-(Δ+sq3 x y z - sq3 u v w)/2) - (y-z)*z*u

theorem marginal_formula (x z u w Δ : ℝ) :
    let y := 1-x-z
    let v := 1-u-w
    let a := (x+u)/2
    let b := (z+w)/2
    let p := (x-u)/2
    let q := (z-w)/2
    3*(lower x y z u v w Δ + lower u v w x y z Δ)/2 -
      cube3 x y z - cube3 u v w - (7/64-3*Δ^2/4) =
    3*((a+b/2-1/2-Δ/2)^2 + ((3/4-2*b)*(b-1/4)^2 + quadLoss a b p q)) := by
  dsimp only [lower,sq3,cube3,quadLoss]
  ring

theorem marginal_final {x y z u v w Δ e : ℝ} (hxy : y ≤ x) (hyz : z ≤ y)
    (hz : 0 ≤ z) (huv : v ≤ u) (hvw : w ≤ v) (hw : 0 ≤ w)
    (hs : x+y+z=1) (ht : u+v+w=1)
    (he0 : lower x y z u v w Δ ≤ e) (he1 : lower u v w x y z Δ ≤ e) :
    7/64-3*Δ^2/4 ≤ 3*e - cube3 x y z - cube3 u v w := by
  have h := marginal_formula x z u w Δ
  dsimp only at h
  rw [show 1-x-z = y by linarith,show 1-u-w = v by linarith] at h
  have hg := scalar_gap (a:=(x+u)/2) (b:=(z+w)/2) (p:=(x-u)/2) (q:=(z-w)/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  linarith only [h,hg,he0,he1,sq_nonneg ((x+u)/2+(z+w)/2/2-1/2-Δ/2)]

#print axioms marginal_final
end Qutrit.Cubic
