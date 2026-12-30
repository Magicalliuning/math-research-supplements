import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum

namespace YangMillsTwistMoment
open scoped BigOperators
noncomputable section

/-- Total absolute weight of the signed expansion of sin^(2k). -/
theorem binomial_mass (k : ℕ) :
    (∑ j ∈ Finset.range (2*k+1), (↑((2*k).choose j) : ℝ)/(2:ℝ)^(2*k)) = 1 := by
  rw [← Finset.sum_div]
  have h : (∑ j ∈ Finset.range (2*k+1), (↑((2*k).choose j) : ℝ)) = (2:ℝ)^(2*k) := by
    exact_mod_cast Nat.sum_range_choose (2*k)
  rw [h,div_self (by positivity)]

variable {ι : Type*} [Fintype ι]

/-- A positive probe prices any sector on which it is bounded below. -/
theorem sector_price (F : Finset ι) (p f : ι → ℝ) {a : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (lo : ∀ i ∈ F, a ≤ f i) :
    a * (∑ i ∈ F, p i) ≤ ∑ i, p i*f i := by
  rw [Finset.mul_sum]
  have each (i : ι) (hi : i ∈ F) : a*p i ≤ p i*f i := by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (lo i hi) (hp i)
  exact (Finset.sum_le_sum each).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun i _ _ => mul_nonneg (hp i) (hf i)))

/-- The initial sector is controlled by the unit shift, separately from the hard probe. -/
theorem initial_price (C : Finset ι) (p angle : ι → ℝ) {a : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (lo : ∀ i ∈ C, a ≤ 1-Real.cos (angle i)) :
    a * (∑ i ∈ C, p i) ≤ 1-∑ i, p i*Real.cos (angle i) := by
  have h := sector_price C p (fun i => 1-Real.cos (angle i)) hp
    (fun i => sub_nonneg.mpr (Real.cos_le_one _)) lo
  simpa [mul_sub,Finset.sum_sub_distrib,total] using h

omit [Fintype ι] in
/-- Uniform errors on all twist ratios cost only their common error if the
absolute coefficients have sum one, also for translated complex filters. -/
theorem filter_stability (s : Finset ι) (a x y : ι → ℂ) {e : ℝ}
    (mass : ∑ i ∈ s, ‖a i‖ = 1) (err : ∀ i ∈ s, ‖x i-y i‖ ≤ e) :
    ‖(∑ i ∈ s, a i*x i)-(∑ i ∈ s, a i*y i)‖ ≤ e := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i ∈ s, ‖a i*(x i-y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖a i‖*e := Finset.sum_le_sum fun i hi => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (err i hi) (norm_nonneg _)
    _ = e := by rw [← Finset.sum_mul,mass,one_mul]

/-- Choose the exponential scale of the final-sector threshold strictly
between the lower and upper budgets of the same-period slab estimate. -/
theorem rate_budget {s I v : ℝ} (hs : 1 < s) (margin : v*s < I*(s-1)) :
    ∃ t : ℝ, v < (s-1)*t ∧ t+v<I := by
  have h : v/(s-1) < I-v := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  obtain ⟨t,ht,ht'⟩ := exists_between h
  exact ⟨t,by simpa [mul_comm] using (div_lt_iff₀ (by linarith : 0<s-1)).1 ht,by linarith⟩
end
end YangMillsTwistMoment
