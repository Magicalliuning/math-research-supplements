import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Jet04
open Finset
set_option maxHeartbeats 650000

def residual (s x y : ℝ) := (s-1+2*y^2)^2 + (2*x*y)^2

theorem dot_bound (s x y : ℝ) (hu : x^2+y^2 ≤ 16) :
    ((s-1)*x)^2 ≤ 16*residual s x y := by
  have hp : 0 ≤ residual s x y := by
    unfold residual
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := mul_nonneg (sub_nonneg.mpr hu) hp
  unfold residual at *
  linarith [sq_nonneg (y*(s-1+2*y^2)+x*(2*x*y))]

theorem price (s x y : ℝ) :
    |s^2-1| ≤ (s+1)^2/8600 + y^2/800 + 2150*residual s x y +
            800*((s+1)*y)^2 := by
  unfold residual
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (s+1+4300*(s-1+2*y^2)), sq_nonneg (y-800*((s+1)*y)),
               sq_nonneg (2*x*y)]
  · linarith [sq_nonneg (s+1-4300*(s-1+2*y^2)), sq_nonneg (y+800*((s+1)*y)),
               sq_nonneg (2*x*y)]

theorem round_price (s : ℝ) :
    |s-(if s<0 then -1 else 1)| ≤ |s^2-1| := by
  split
  · rename_i h
    rw [show s^2-1=(s+1)*(s-1) by ring,abs_mul,sub_neg_eq_add]
    have ha : 1 ≤ |s-1| := by rw [abs_of_neg (by linarith : s-1<0)]; linarith
    simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg (s+1))
  · rename_i h
    rw [show s^2-1=(s-1)*(s+1) by ring,abs_mul]
    have ha : 1 ≤ |s+1| := by rw [abs_of_nonneg (by linarith : 0≤s+1)]; linarith
    simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg (s-1))

variable {ι : Type*} (F : Finset ι) (s x y : ι → ℝ)

theorem parity_gap (hc : F.card=312) (hs : ∑ i ∈ F, s i = -13) :
    1 ≤ ∑ i ∈ F, |(s i)^2-1| := by
  classical
  let k := (F.filter (fun i => s i<0)).card
  have hr : ∑ i ∈ F, (if s i<0 then (-1:ℝ) else 1)=312-2*(k:ℝ) := by
    calc
      _ = ∑ i ∈ F, ((1:ℝ)-2*(if s i<0 then 1 else 0)) := by
        apply sum_congr rfl
        intro i _
        split <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib,← mul_sum,← sum_filter]
        simp [k,hc]
  calc
    _ ≤ |∑ i ∈ F, (s i-(if s i<0 then (-1:ℝ) else 1))| := by
      rw [sum_sub_distrib,hs,hr]
      rcases le_or_gt k 162 with h|h
      · have : (k:ℝ) ≤ 162 := by exact_mod_cast h
        linarith [neg_le_abs ((-13:ℝ)-(312-2*(k:ℝ)))]
      · have hh : 163 ≤ k := by omega
        have : 163 ≤ (k:ℝ) := by exact_mod_cast hh
        linarith [le_abs_self ((-13:ℝ)-(312-2*(k:ℝ)))]
    _ ≤ ∑ i ∈ F, |s i-(if s i<0 then -1 else 1)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum (fun i _ => round_price (s i))

theorem energy (hc : F.card=312) (hs : ∑ i ∈ F, s i = -13)
    (hs2 : ∑ i ∈ F, (s i+1)^2 = 598)
    (hy : ∑ i ∈ F, y i^2 ≤ 325)
    (hu : ∀ i ∈ F, x i^2+y i^2 ≤ 16)
    (hf : ∑ i ∈ F, ((s i+1)*y i)^2 = ∑ i ∈ F, ((s i-1)*x i)^2) :
    1/31250 < ∑ i ∈ F, residual (s i) (x i) (y i) := by
  have hb := sum_le_sum (s:=F) (fun i hi => dot_bound (s i) (x i) (y i) (hu i hi))
  rw [← mul_sum] at hb
  have hp := sum_le_sum (s:=F) (fun i _ => price (s i) (x i) (y i))
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,hs2,hf] at hp
  linarith [parity_gap F s hc hs]

theorem curvature (d l z : ℝ) (hd : 0≤d)
    (hz : 1/31250 < z) (hl : 8*z/(25*26^2) ≤ l)
    (hj : l ≤ 2*d^2+4*(7/25)*d) :
    1/100000000 < d ∧ 1/10000000000000000 < d^2 := by
  have h : 1/100000000 < d := by
    by_contra! he
    nlinarith
  constructor
  · exact h
  · nlinarith

end Jet04
#print axioms Jet04.dot_bound
#print axioms Jet04.price
#print axioms Jet04.round_price
#print axioms Jet04.parity_gap
#print axioms Jet04.energy
#print axioms Jet04.curvature
