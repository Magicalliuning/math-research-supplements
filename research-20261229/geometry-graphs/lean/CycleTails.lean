import CyclePairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

/-! Tail estimates with no floating-point exponents. -/
namespace OMA.S_half_connected_spanning_subgraphs.CycleSwitch
open Finset

/-- A bound on twice the deficit in internal complete-graph edges. The
other blocks have upper bound b, the size of the second largest block. -/
theorem deficit {ι : Type*} (s : Finset ι) (t : ι → ℤ) (h U u v : ℤ)
    (hu : 0 ≤ u) (hs : ∑ i ∈ s, t i = h+u)
    (hsmall : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ h+u-v)
    (horder : h+u-v ≤ h+U-u) :
    U*u + h*v ≤ (h+U)^2+h^2 - ((h+U-u)^2 + ∑ i ∈ s, t i ^ 2) := by
  have hsum : ∑ i ∈ s, t i ^ 2 ≤ (h+u-v) * (h+u) := by
    calc
      _ ≤ ∑ i ∈ s, (h+u-v) * t i :=
        sum_le_sum fun i hi => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hsmall i hi).2 (hsmall i hi).1
      _ = _ := by rw [←mul_sum,hs]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr horder)]

lemma small_factor (h : ℕ) (hh : 15 ≤ h) :
    9 * (4 * (h:ℚ))^2 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hv : (15:ℚ) ≤ h := by exact_mod_cast hh
    rw [pow_succ,Nat.cast_succ]
    nlinarith [sq_nonneg ((h:ℚ)-15)]

lemma scaled_term (h v : ℕ) (hh : 15 ≤ h) (t : ℚ)
    (ht : t^2 * 2^(h*v) ≤ (4 * (h:ℚ))^(2*v)) :
    |t| ≤ (1/3:ℚ)^v := by
  have hu : (4 * (h:ℚ))^(2*v) ≤ ((1/3:ℚ)^v)^2 * 2^(h*v) := by
    rw [pow_mul,pow_mul (2:ℚ),←pow_mul (1/3:ℚ),Nat.mul_comm v,pow_mul,←mul_pow]
    apply pow_le_pow_left₀ (sq_nonneg _) _ _
    linarith [small_factor h hh]
  have hv : |t| ^ 2 ≤ ((1/3:ℚ)^v)^2 := by
    rw [sq_abs]
    exact le_of_mul_le_mul_right (ht.trans hu) (by positivity)
  exact le_of_sq_le_sq hv (by positivity)

lemma finite_series (n : ℕ) :
    (∑ i ∈ range n, ((i:ℚ)+2)*(1/3:ℚ)^(i+1)) +
    ((2*(n:ℚ)+5)/4)*(1/3:ℚ)^n = 5/4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    rw [pow_succ]
    linarith

theorem relative_error (h n : ℕ) (hh : 15 ≤ h) (t : ℕ → ℚ)
    (ht : ∀ i ∈ range n, (t i)^2 * 2^(h*(i+1)) ≤ (4 * (h:ℚ))^(2*(i+1))) :
    |∑ i ∈ range n, (((i:ℚ)+2)/2) * t i| ≤ 5/8 := by
  have hsum := finite_series n
  have hr : 0 ≤ ((2*(n:ℚ)+5)/4)*(1/3:ℚ)^n := by positivity
  calc
    _ ≤ ∑ i ∈ range n, |(((i:ℚ)+2)/2) * t i| := abs_sum_le_sum_abs _ _
    _ ≤ (1/2:ℚ) * ∑ i ∈ range n, ((i:ℚ)+2)*(1/3:ℚ)^(i+1) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ ((i:ℚ)+2)/2)]
      have hl := scaled_term h (i+1) hh (t i) (ht i hi)
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℚ) ≤ (i:ℚ)+2)]
    _ ≤ 5/8 := by linarith

theorem equal_sign (h n : ℕ) (hh : 15 ≤ h) (t : ℕ → ℚ)
    (ht : ∀ i ∈ range n, (t i)^2 * 2^(h*(i+1)) ≤ (4 * (h:ℚ))^(2*(i+1)))
    (scale gap : ℚ) (hp : 0 < scale)
    (he : gap = (-1:ℚ)^(h+1) * scale * (1+∑ i ∈ range n, (((i:ℚ)+2)/2) * t i)) :
    0 < (-1:ℚ)^(h+1) * gap := by
  have hk : (-1:ℚ)^(h+1) * (-1:ℚ)^(h+1) = 1 := by
    rw [←mul_pow]
    norm_num
  rw [he,←mul_assoc,←mul_assoc,hk,one_mul]
  apply mul_pos hp
  linarith [(abs_le.mp (relative_error h n hh t ht)).1]

#print axioms deficit
#print axioms scaled_term
#print axioms relative_error
#print axioms equal_sign
end OMA.S_half_connected_spanning_subgraphs.CycleSwitch
