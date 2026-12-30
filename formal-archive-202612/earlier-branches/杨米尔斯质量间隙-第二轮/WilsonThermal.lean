import Mathlib

open Finset
namespace WilsonThermal

/-- Chebyshev comparison of two heat sums. Here a_i = λ_i^h,
b_i = λ_i^(N-2h), both are increasing in the same λ_i. -/
theorem pair_sign {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h k : ℕ) :
    0 ≤ (x^h-y^h)*(x^k-y^k) := by
  rcases le_total x y with he | he
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ hx he h)) (sub_nonpos.mpr (pow_le_pow_left₀ hx he k))
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy he h))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy he k))

theorem thermal_pair {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i j, 0 ≤ (a i-a j)*(b i-b j)) :
    (∑ i ∈ s, a i*b i)*(∑ j ∈ s, a j^2) ≤
      (∑ i ∈ s, a i^2*b i)*(∑ j ∈ s, a j) := by
  have term (i j : ι) :
      a i*b i*a j^2 + a i^2*(a j*b j) ≤
      a i^2*b i*a j + a i*(a j^2*b j) := by
    nlinarith only [mul_nonneg (mul_nonneg (ha i) (ha j)) (hab i j)]
  have h := sum_le_sum (s := s) (fun i _ =>
    sum_le_sum (s := s) (fun j _ => term i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith only [h]

/-- Z_{N-h} Z_{2h} ≤ Z_N Z_h, allowing zero eigenvalues and k=0. -/
theorem thermal_sums {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h k : ℕ) :
    (∑ i ∈ s, x i^(h+k))*(∑ j ∈ s, x j^(2*h)) ≤
      (∑ i ∈ s, x i^(2*h+k))*(∑ j ∈ s, x j^h) := by
  have ht := thermal_pair s (fun i => x i^h) (fun i => x i^k)
    (fun i => pow_nonneg (hx i) _) (fun i j => pair_sign (hx i) (hx j) h k)
  simpa only [pow_add, show 2*h = h*2 by omega, pow_mul] using ht

/-- The physical-period information estimate bounds the collision
probability for the shorter period. -/
theorem collision {J A B C D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (hd : 0 < D) (cmp : C*B ≤ D*A)
    (hJ : J ≤ Real.log (A*C/D)) :
    B/A^2 ≤ Real.exp (-J) := by
  have h : Real.exp J ≤ A*C/D := (Real.le_log_iff_exp_le (by positivity)).mp hJ
  have e := (le_div_iff₀ hd).mp h
  rw [Real.exp_neg, le_inv_comm₀ (by positivity) (by positivity)]
  rw [inv_div, le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [mul_le_mul_of_nonneg_right e hb.le, mul_le_mul_of_nonneg_left cmp ha.le]

end WilsonThermal

#print axioms WilsonThermal.pair_sign
#print axioms WilsonThermal.thermal_pair
#print axioms WilsonThermal.thermal_sums
#print axioms WilsonThermal.collision
