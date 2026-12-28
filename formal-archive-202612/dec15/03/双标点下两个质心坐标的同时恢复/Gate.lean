import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace Gate
open Set
noncomputable section
set_option maxHeartbeats 800000
def score (q y : ℝ) := (4*q-1+3*y)/(1-q)^4
def top (q y : ℝ) := (q+y)/(1-q)
def endVal (a b q y : ℝ) :=
   ((3-top a b)*q-1+top a b+2*y)/((1-a)*(1-q)^3)
theorem factor {a b q y : ℝ} (ha : a < 1) (hq : q < 1) :
    endVal a b q y = (-1+top a b+2*top q y)/((1-a)*(1-q)^2) := by
  have : 0 < 1-q := by linarith
  have : 0 < 1-a := by linarith
  unfold endVal top
  field_simp
  ring

theorem endDeriv {a b q y : ℝ} (ha : a < 1) (hq : q < 1) :
    HasDerivAt (fun v => endVal a b v y)
      (2*(3*top q y+top a b)/((1-a)*(1-q)^3)) q := by
  have A : 0 < 1-a := by linarith
  have Q : 0 < 1-q := by linarith
  have F := ((((hasDerivAt_id' q).const_mul (3-top a b)).sub_const 1).add_const
    (top a b)).add_const (2*y)
  have G := (((hasDerivAt_id' q).const_sub 1).pow 3).const_mul (1-a)
  apply (F.div G (mul_pos A (pow_pos Q 3)).ne').congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat,Nat.reduceSub]
  unfold top
  field_simp
  ring

theorem ray {a b k j s : ℝ} (ha : a < 1) (hq : a+k*s < 1) :
    HasDerivAt (fun w => w^2 * endVal a b (a+k*w) (b+j*w))
      (2*s*score (a+k*s) (b+j*s)) s := by
  have A : 0 < 1-a := by linarith
  have Q : 0 < 1-(a+k*s) := by linarith
  have U := ((hasDerivAt_id' s).const_mul k).const_add a
  have V := ((hasDerivAt_id' s).const_mul j).const_add b
  have F := ((((U.const_mul (3-top a b)).sub_const 1).add_const
    (top a b)).add (V.const_mul 2))
  have G := ((U.const_sub 1).pow 3).const_mul (1-a)
  apply (((hasDerivAt_id' s).pow 2).mul (F.div G (mul_pos A (pow_pos Q 3)).ne')).congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply,Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold score top
  field_simp
  ring

theorem rayIntegral {a b k j z : ℝ} (ha : a < 1) (z0 : 0 ≤ z) (hz : a+k*z < 1) :
   (∫ s in (0:ℝ)..z, 2*s*score (a+k*s) (b+j*s)) = z^2*endVal a b (a+k*z) (b+j*z) := by
  have h (s : ℝ) (hs : s ∈ uIcc 0 z) : a+k*s < 1 := by
    rw [uIcc_of_le z0] at hs
    rcases le_total k 0 with h0|h0
    · linarith [mul_nonpos_of_nonpos_of_nonneg h0 hs.1]
    · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 h0)) hz
  have F : ContinuousOn (fun s => 2*s*score (a+k*s) (b+j*s)) (uIcc 0 z) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    exact fun s hs => pow_ne_zero _ (sub_pos.mpr (h s hs)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => s^2*endVal a b (a+k*s) (b+j*s)) (fun s hs => ray ha (h s hs)) F.intervalIntegrable]
  simp
theorem cutDerivative {a b q y v u j : ℝ} (ha : a < 1) (hq : q < 1) (hy : y=b+j*v) :
   2*v*endVal a b q y +
   v^2*(2*(3*top q y+top a b)*u/((1-a)*(1-q)^3)+2*j/((1-a)*(1-q)^3))
   - 2*v*score q y =
   2*v*(v*u-(q-a))*(3*top q y+top a b)/((1-a)*(1-q)^3) := by
  have ha' : 0 < 1-a := by linarith
  have hq' : 0 < 1-q := by linarith
  subst y
  unfold score endVal top
  field_simp
  ring

theorem raiseEnd {a b q y : ℝ} (ha : a < 1) (hq : q < 1) (hn : top a b ≤ 0)
    (he : 0 ≤ endVal a b q y) : 0 < 3*top q y+top a b := by
  rw [factor ha hq] at he
  have hd := mul_pos (sub_pos.mpr ha) (sq_pos_of_pos (sub_pos.mpr hq))
  have hp := (le_div_iff₀ hd).mp he
  linarith

theorem sideSigns {h X Y : ℝ} (hh : 0 < h) (hx : X ≤ 0) :
    (0 ≤ X+h*Y → 0 ≤ Y) ∧ (0 ≤ X-h*Y → Y ≤ 0) := by
  constructor
  · intro h0
    exact nonneg_of_mul_nonneg_right (show 0 ≤ h*Y by linarith) hh
  · intro h0
    exact nonpos_of_mul_nonpos_right (show h*Y ≤ 0 by linarith) hh

theorem combine {a b c d m : ℝ} (h : a+m*b=0) (k : c+m*d=0) (u : b < 0) (v : 0 < d) :
   0 < d-b ∧ d*a+(-b)*c=0 ∧ d*b+(-b)*d=0 := by
  refine ⟨by linarith,?_,by ring⟩
  linear_combination d*h-b*k

#print axioms cutDerivative
#print axioms raiseEnd
#print axioms sideSigns
#print axioms combine
#print axioms factor
#print axioms endDeriv
#print axioms ray
#print axioms rayIntegral
end
end Gate
