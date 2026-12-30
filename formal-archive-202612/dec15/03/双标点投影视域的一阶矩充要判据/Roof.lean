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
namespace Roof
noncomputable section
open Set
set_option maxHeartbeats 700000
def D (q : ℝ) := (4*q-1)/(1-q)^4
def G (x : ℝ) := (3*x-1)*(1+x)^3
theorem change {q : ℝ} (hq : q < 1) : G (q/(1-q)) = D q := by
  unfold D G
  have : 0 < 1-q := by linarith
  field_simp
  ring

def prim (t s q : ℝ) := s^2*(1-t)*((3+t)*q-(1+t))/(1-q)^3
theorem derivative (t k s : ℝ) (ht : t<1) (h : -t/(1-t)+k*s < 1) :
    HasDerivAt (fun z : ℝ => prim t z (-t/(1-t)+k*z))
      (2*s*D (-t/(1-t)+k*s)) s := by
  let q := -t/(1-t)+k*s
  have em : 0 < 1-q := by dsimp [q]; linarith
  have rel : (1-t)*k*s = (1-t)*q+t := by
    have : 0 < 1-t := by linarith
    unfold q
    field_simp
    ring
  have Q : HasDerivAt (fun z : ℝ => -t/(1-t)+k*z) k s :=
    (hasDerivAt_id' s).const_mul k |>.const_add (-t/(1-t)) |>.congr_deriv (by ring)
  have A := (((hasDerivAt_id' s).pow 2).mul_const (1-t)).mul
    ((Q.const_mul (3+t)).sub_const (1+t))
  have B := (Q.const_sub 1).pow 3
  have B0 : (1-(-t/(1-t)+k*s))^3 ≠ 0 := pow_ne_zero _ em.ne'
  apply (A.div B B0).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold D
  generalize hq : -t/(1-t)+k*s = v
  have hv : 0 < 1-v := by rw [← hq]; exact em
  have hkv : (1-t)*k*s = (1-t)*v+t := by rw [← hq]; exact rel
  field_simp
  linear_combination (2*(3+t)*v-2*t)*s*hkv

theorem balance (t s : ℝ) (ht : 0 < t) :
    prim t s (t/(3+t)) = s^2*G (t/3) := by
  have ha : 0 < 3+t := by linarith
  have hb : 0 < 1 - t/(3+t) := by rw [sub_pos,div_lt_iff₀ ha]; linarith
  unfold prim G
  field_simp
  ring

theorem lineIntegral {t k z : ℝ} (ht : t < 1) (k0 : 0 ≤ k)
    (z0 : 0 ≤ z) (hz : -t/(1-t)+k*z < 1) :
    (∫ s in (0:ℝ)..z, 2*s*D (-t/(1-t)+k*s)) = prim t z (-t/(1-t)+k*z) := by
  have h1 (s : ℝ) (hs : s ∈ uIcc 0 z) : -t/(1-t)+k*s < 1 := by
    rw [uIcc_of_le z0] at hs
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 k0)) hz
  have F : ContinuousOn (fun s => 2*s*D (-t/(1-t)+k*s)) (uIcc 0 z) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    exact fun s hs => pow_ne_zero _ (sub_pos.mpr (h1 s hs)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => prim t s (-t/(1-t)+k*s)) (fun s hs => derivative t k s ht (h1 s hs))
    F.intervalIntegrable]
  simp [prim]

theorem cutoffIntegral {t k z : ℝ} (hp : 0 < t) (ht : t < 1) (k0 : 0 ≤ k)
    (z0 : 0 ≤ z) (hz : -t/(1-t)+k*z = t/(3+t)) :
    (∫ s in (0:ℝ)..z, 2*s*D (-t/(1-t)+k*s)) = z^2*G (t/3) := by
  have h : -t/(1-t)+k*z < 1 := by
    rw [hz,div_lt_iff₀ (by linarith : 0 < 3+t)]
    linarith
  rw [lineIntegral ht k0 z0 h,hz,balance t z hp]

theorem negativeIntegral {t k z : ℝ} (hp : 0 < t) (ht : t < 1) (k0 : 0 ≤ k)
    (z0 : 0 < z) (hz : -t/(1-t)+k*z < t/(3+t)) :
    (∫ s in (0:ℝ)..z, 2*s*D (-t/(1-t)+k*s)) < 0 := by
  have h := lt_trans hz (show t/(3+t) < 1 by rw [div_lt_iff₀ (by linarith : 0 < 3+t)]; linarith)
  rw [lineIntegral ht k0 z0.le h]
  rw [lt_div_iff₀ (by linarith : 0 < 3+t)] at hz
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos z0) (sub_pos.mpr ht))
      (by linarith)) (pow_pos (sub_pos.mpr h) _)

#print axioms lineIntegral
#print axioms cutoffIntegral
#print axioms negativeIntegral

theorem split {L R a b : ℝ} {F H : ℝ → ℝ}
    (hab : a ≤ b) (fa : F a < 0 ∨ L = a) (gb : H b < 0 ∨ b = R)
    (fa0 : F a ≤ 0) (gb0 : H b ≤ 0)
    (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn H (Icc a b)) :
    (∃ c ∈ Icc a b, 0 ≤ F c ∧ 0 ≤ H c) ∨
    (∃ c ∈ Icc a b, (F c < 0 ∨ L = c) ∧ (H c < 0 ∨ c = R)) := by
  by_cases u : H a < 0
  · exact Or.inr ⟨a,left_mem_Icc.mpr hab,fa,Or.inl u⟩
  by_cases v : F b < 0
  · exact Or.inr ⟨b,right_mem_Icc.mpr hab,Or.inl v,gb⟩
  have h : (0 : ℝ) ∈ Icc ((F-H) a) ((F-H) b) := by
    simp only [mem_Icc,Pi.sub_apply]
    constructor <;> linarith
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hab (hf.sub hg) h
  simp only [Pi.sub_apply] at he
  rcases lt_or_ge (F c) 0 with h0|h0
  · exact Or.inr ⟨c,hc,Or.inl h0,Or.inl (by linarith)⟩
  · exact Or.inl ⟨c,hc,h0,by linarith⟩
#print axioms change
#print axioms derivative
#print axioms balance
#print axioms split
end
end Roof
