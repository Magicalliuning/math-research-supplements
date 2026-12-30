import Mathlib

namespace Cut04
open Finset
set_option maxHeartbeats 650000

/-- A rank-one reshuffle preserves a positive diagonal only when the
    log diagonal is constant. The two maps are permutations in j. -/
theorem log_flat {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (a b : ι → Equiv.Perm ι)
    (h : ∀ i j, f i + f j = f (a i j) + f (b i j)) :
    ∀ i k, f i = f k := by
  have hs (i : ι) : (Fintype.card ι : ℝ)*f i = ∑ j, f j := by
    have g := sum_congr (s₁ := univ) rfl (fun j _ => h i j)
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      Equiv.sum_comp (a i) f, Equiv.sum_comp (b i) f] at g
    linarith
  intro i k
  have : Nonempty ι := ⟨i⟩
  exact mul_left_cancel₀ (show (Fintype.card ι : ℝ) ≠ 0 by positivity)
    ((hs i).trans (hs k).symm)

/-- The fourth-power bound is applied only to probabilities. -/
theorem weighted_fourth {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ℝ)
    (h : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (h2 : ∑ i, (w i)^2 = s) :
    s^3 ≤ ∑ i, (w i)^4 := by
  have hs : 0 ≤ s := by rw [← h2]; exact sum_nonneg fun i _ => sq_nonneg _
  have hh (i : ι) : 0 ≤ (w i)^4 - (3*s^2)*(w i)^2 + (2*s^3)*w i := by
    have := h i
    have g : 0 ≤ w i * (w i - s)^2 * (w i + 2*s) := by positivity
    linarith
  have t := sum_nonneg (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2] at t
  linarith

/-- Scalar part of AlyciaBHZ's stabilizer-row bound. -/
theorem scalar_bound (p s : ℝ) (hp : 3 ≤ p) (hs : 1/p ≤ s) :
    2 - 1/p^2 ≤ p*s^2 + p*(p-1)*s^3 + 2*p/(p-1)*(1-s)^2 := by
  have h : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 ≤ p-3 := by linarith
  have h3 : 0 ≤ s-1/p := by linarith
  have g : p*s^2 + p*(p-1)*s^3 + 2*p/(p-1)*(1-s)^2 - (2 - 1/p^2) =
      (p-3)/p * (s-1/p) + (p*(p+1)/(p-1) + 3*(p-1))*(s-1/p)^2 +
        p*(p-1)*(s-1/p)^3 := by
    field_simp
    ring
  rw [← sub_nonneg, g]
  positivity

/-- Quantitative cost of a stabilizer outcome, given the variance bound
    on the p(p-1) label strip. -/
theorem strip (p w c a e : ℝ) (hp : 3 ≤ p) (he : 0 ≤ e)
    (h1 : w^2 ≤ a) (h2 : p*(p-1)*(a-c)^2 ≤ p^2*e) :
    w^2 ≤ c + Real.sqrt (p*e/(p-1)) := by
  have h : 0 < p := by linarith
  have h' : 0 < p-1 := by linarith
  have hh : (a-c)^2 ≤ p*e/(p-1) := by
    rw [le_div_iff₀ h']
    apply le_of_mul_le_mul_left _ h
    linarith
  have h3 := Real.sqrt_nonneg (p*e/(p-1))
  have h4 := Real.sq_sqrt (show 0 ≤ p*e/(p-1) by positivity)
  nlinarith

/-- If all local degrees are divisible by four, so is the sum. -/
theorem field_degree {ι : Type*} [Fintype ι] (e f : ι → ℕ)
    (hf : ∀ i, 2 ∣ f i) (hv : ∀ i, ¬4 ∣ f i → 2 ∣ e i) :
    4 ∣ ∑ i, e i * f i := by
  apply dvd_sum
  intro i _
  by_cases h : 4 ∣ f i
  · exact dvd_mul_of_dvd_right h _
  · simpa using Nat.mul_dvd_mul (hv i h) (hf i)

#print axioms log_flat
#print axioms weighted_fourth
#print axioms scalar_bound
#print axioms strip
#print axioms field_degree
end Cut04
