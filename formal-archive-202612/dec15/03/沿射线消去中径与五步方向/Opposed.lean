import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Opposed
-- Primitive after deleting the contribution of the common inner radius.
def W (x : ℚ) : ℚ := 6*x^2+8*x^3+3*x^4
def cut (v c x : ℚ) : ℚ :=
  let A := (1720/1000-c)/(1726/1000)
  let B := (1720/1000+v)/(1726/1000)
  6*A^2*x^2+8*A*B*x^3+3*B^2*x^4
def T6 (s : ℚ) : ℚ := 32*s^6-48*s^4+18*s^2-1
def supports (v c s : ℚ) : Prop :=
  87/100 < s ∧ s < 1 ∧ T6 s < 0 ∧
  (1+v^2)*(T6 s)^2 < v^2 ∧ (1+v^2)*s^12 < c^2 ∧
  v*(27/64)<c ∧ c<172/100
instance (v c s : ℚ) : Decidable (supports v c s) := by unfold supports; infer_instance

theorem rationalCaps :
    supports (12/10) (935/1000) (917994/1000000) ∧
    supports 3 (1589/1000) (891583/1000000) := by decide +kernel

theorem integral :
    let b : ℚ := 27/64
    let z : ℚ := 36/100
    let a : ℚ := 752/3000
    W b - (cut (12/10) (935/1000) z - cut (12/10) (935/1000) a)
        - (cut 3 (1589/1000) b - cut 3 (1589/1000) z) < 998/1000 := by
  decide +kernel

theorem atThird (t : ℝ) :
    6*t^2*(t/3)^2+8*t*(t/3)^3+3*(t/3)^4 = t^4 := by ring

theorem negative (t : ℝ) :
    6*t^2*t^2-8*t*t^3+3*t^4 = t^4 := by ring

theorem thirdCost {r R t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ R)
    (ht : 0 < t) (ht1 : t < 1) :
    (6*(t/3)^2+8*(t/3)^3+3*(t/3)^4)*(R^2-r^2) ≤ R^2-t^2*r^2 := by
  have hW : 6*(t/3)^2+8*(t/3)^3+3*(t/3)^4 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht1.le)
      (by positivity : 0 ≤ 1+t+t^2/3+t^3/27),ht1]
  linarith only [mul_le_mul_of_nonneg_right hW (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 2)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le)
      (by positivity : 0 ≤ 1+t)) (sq_nonneg r)]

theorem closeAngles {total loss diff radial : ℝ} (ht : 0 ≤ total)
    (hr : 0 ≤ radial)
    (hd : 57/100*total + diff^2/2 + radial ≤ loss) (hl : loss ≤ 24/100000000) :
    total < 43/100000000 ∧ -(7/10000) < diff ∧ diff < 7/10000 ∧
    radial ≤ 24/100000000 := by
  constructor
  · linarith [sq_nonneg diff]
  constructor
  · by_contra! h
    linarith [mul_nonneg (by linarith : 0 ≤ -diff-7/10000)
      (by linarith : 0 ≤ -diff+7/10000)]
  constructor
  · by_contra! h
    linarith [mul_nonneg (by linarith : 0 ≤ diff-7/10000)
      (by linarith : 0 ≤ diff+7/10000)]
  · linarith [sq_nonneg diff]

theorem marker {t h : ℝ} (hu : t ≤ 75/100+7/10000)
    (hl : 75/100-7/10000-24/100000000 ≤ t)
    (hh : 433/1000-7/10000-24/100000000 ≤ h) :
    0 < t ∧ t ≤ 752/1000 ∧ 172/100*(1-t) < h := by
  constructor
  · linarith
  constructor <;> linarith

theorem align {dist : ℝ} (h : (499/1000)^2*dist^2/2 ≤ 43/100000000) :
    dist < 2/1000 := by
  by_contra! hh
  linarith [mul_nonneg (by linarith : 0 ≤ dist-2/1000)
    (by linarith : 0 ≤ dist+2/1000)]

#print axioms rationalCaps
#print axioms integral
#print axioms atThird
#print axioms negative
#print axioms thirdCost
#print axioms closeAngles
#print axioms marker
#print axioms align
end Opposed
