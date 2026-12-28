import Mathlib.Tactic

/- Sparse degree forecasts on one bipartition class.
   R is the conditional value of the scaled terminal objective.
   These are finite supporting results, not a proof of Erdos86. -/
namespace E86Forecast
open Finset
noncomputable section

theorem face_charge (g a x w : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    x*g - a ≤ w*(g-a) + |x-w| + a*(x-1) := by
  have h : |g-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have k : (x-w)*(g-a) ≤ |x-w| := calc
    _ ≤ |(x-w)*(g-a)| := le_abs_self _
    _ = |x-w| * |g-a| := abs_mul _ _
    _ ≤ |x-w| := mul_le_of_le_one_right (abs_nonneg _) h
  linarith

theorem pair_moment (q : ℝ) (a b c : ℕ) (h : q ≠ 0) (hl : c ≤ a+b) :
    q^(a+b-c) / (q^a * q^b) = 1 / q^c := by
  rw [← pow_add, div_eq_div_iff (pow_ne_zero _ h) (pow_ne_zero _ h),
      ← pow_add, Nat.sub_add_cancel hl, one_mul]

theorem split_value (q u v : ℝ) (b : ℝ) :
    b*v+(1-b)*u - (q*v+(1-q)*u) = (b-q)*(v-u) := by ring

/-- Every mask path, including adversarially chosen ones. -/
theorem budget (N : ℕ) (q a e : ℝ) (d b t R : ℕ → ℝ)
    (hinit : R 0 ≤ q*N*e)
    (hterm : (∑ i ∈ range N, b i*d i) - q*N*a ≤ R N)
    (hstep : ∀ i ∈ range N, R (i+1)-R i = (b i-q)*t i) :
    (∑ i ∈ range N, (q*t i+b i*(d i-t i))) ≤ q*N*(a+e) := by
  have hh : (∑ i ∈ range N, (q*t i+b i*(d i-t i))) =
      (∑ i ∈ range N, b i*d i) - (R N-R 0) := by
    rw [← sum_range_sub R N, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [hstep i hi]
    ring
  rw [hh]
  linarith

theorem comparison (q d t : ℝ) :
    q*d + min q (1-q)*|d-t| ≤ q*t+(if d > t then (1:ℝ) else 0)*(d-t) := by
  split
  next h =>
    rw [abs_of_pos (sub_pos.mpr h)]
    linarith [mul_le_mul_of_nonneg_right (min_le_right q (1-q)) (sub_nonneg.mpr h.le)]
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    linarith [mul_le_mul_of_nonneg_right (min_le_left q (1-q))
        (sub_nonneg.mpr (le_of_not_gt h))]

theorem forecast (N : ℕ) (q a e : ℝ) (d t R : ℕ → ℝ)
    (hinit : R 0 ≤ q*N*e)
    (hterm : (∑ i ∈ range N, (if d i > t i then (1:ℝ) else 0)*d i) - q*N*a ≤ R N)
    (hstep : ∀ i ∈ range N, R (i+1)-R i =
      ((if d i > t i then (1:ℝ) else 0)-q)*t i) :
    q*(∑ i ∈ range N, d i) + min q (1-q)*(∑ i ∈ range N, |d i-t i|) ≤ q*N*(a+e) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact le_trans (sum_le_sum fun i _ => comparison q (d i) (t i))
    (budget N q a e d (fun i => if d i > t i then 1 else 0) t R hinit hterm hstep)

theorem sparse_cost (q d t : ℝ) (hq' : q ≤ 1/2) :
    (if d > t then (2*q) else 0) * (d-t) - q*(d-t) = q*|d-t| ∧ 2*q ≤ 1 := by
  constructor
  · split
    next h => rw [abs_of_pos (sub_pos.mpr h)]; ring
    next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]; ring
  · linarith

theorem edge_probe (q d t : ℝ) :
    (q*(1+d-t)-q)*(d-t) = q*(d-t)^2 := by ring

theorem trigger (q d t z : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hz : 0 < z) (hd : d ≤ 1) :
    let b := if d > t+z then (1:ℝ) else 0
    q*t+z*b ≤ q*t+b*(d-t) ∧ d ≤ min 1 (t+z+b) ∧ 0 ≤ q*t := by
  dsimp only
  split
  next h => exact ⟨by linarith, le_min hd (by linarith), mul_nonneg hq ht⟩
  next h => exact ⟨by linarith, le_min hd (by linarith), mul_nonneg hq ht⟩

theorem independent_masks (u q : ℝ) :
    q*(1-q)*|u-0|+(1-q)*q*|0-u| = 2*q*(1-q)*|u| := by
  rw [sub_zero, zero_sub, abs_neg]
  ring

theorem erase_cost (a d t : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    a*d ≤ (1-a)*|d-t|+a*|t| := by
  have h := mul_le_mul_of_nonneg_left
    (show d ≤ |d-t| + |t| by linarith [le_abs_self (d-t), le_abs_self t]) ha
  linarith [mul_le_mul_of_nonneg_right (show a ≤ 1-a by linarith) (abs_nonneg (d-t))]

end
end E86Forecast

#print axioms E86Forecast.face_charge
#print axioms E86Forecast.pair_moment
#print axioms E86Forecast.split_value
#print axioms E86Forecast.budget
#print axioms E86Forecast.comparison
#print axioms E86Forecast.forecast
#print axioms E86Forecast.sparse_cost
#print axioms E86Forecast.edge_probe
#print axioms E86Forecast.trigger
#print axioms E86Forecast.independent_masks
#print axioms E86Forecast.erase_cost
