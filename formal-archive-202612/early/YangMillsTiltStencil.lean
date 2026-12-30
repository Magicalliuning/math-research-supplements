import Mathlib

namespace YangMillsTiltStencil
open Finset Filter
open scoped Topology
noncomputable section

def partialExp (k : ℕ) (x : ℝ) := ∑ j ∈ range k, x^j / (j.factorial : ℝ)

theorem partial_limit (x : ℝ) : Tendsto (fun n => partialExp n x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem term_cap {a q x : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : |x| ≤ q*a) {k j : ℕ} (hj : k ≤ j) :
    |x^j/(j.factorial:ℝ)| ≤ q^k*(a^j/(j.factorial:ℝ)) := by
  rw [abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (q*a)^j := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 hj) (pow_nonneg ha j)

theorem tail_cap {a q x : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : |x| ≤ q*a) (k : ℕ) : |Real.exp x-partialExp k x| ≤ q^k*Real.exp a := by
  apply le_of_tendsto ((partial_limit x).sub_const (partialExp k x)).abs
  filter_upwards [eventually_ge_atTop k] with n hn
  unfold partialExp
  rw [← sum_Ico_eq_sub _ hn]
  calc
    _ ≤ ∑ j ∈ Ico k n, |x^j / (j.factorial:ℝ)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ Ico k n, q^k*(a^j/(j.factorial:ℝ)) := sum_le_sum (fun j hj => term_cap ha hq hq1 hx (mem_Ico.mp hj).1)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
      apply le_trans _ (Real.sum_le_exp_of_nonneg ha n)
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (mem_Ico.mp hj).2
      · intro j _ _
        positivity

/-- Uniform error even when the damped energy a has no upper bound. -/
theorem damped_tail {a q x : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : |x| ≤ q*a) (k : ℕ) :
    |Real.exp (-a)*Real.exp x-Real.exp (-a)*partialExp k x| ≤ q^k := by
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-a)*(q^k*Real.exp a) := mul_le_mul_of_nonneg_left (tail_cap ha hq hq1 hx k) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_neg]; field_simp

theorem damped_contract {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a) (k : ℕ) :
    |Real.exp (-a)*partialExp k x| ≤ 1 := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_eq_div]
  apply (div_le_one (Real.exp_pos _)).mpr
  calc
    _ ≤ ∑ j ∈ range k, |x^j/(j.factorial:ℝ)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range k, a^j/(j.factorial:ℝ) := by
      apply sum_le_sum; intro j _
      simpa using term_cap ha (by norm_num : (0:ℝ) ≤ 1) le_rfl (by simpa using hx : |x| ≤ 1*a) (Nat.zero_le j)
    _ ≤ _ := Real.sum_le_exp_of_nonneg ha k
end
end YangMillsTiltStencil
