import Mathlib

namespace WilsonOrbit
open Finset
open scoped Classical

/-- On a subspace whose rescaled Rayleigh quotient is below one,
    conditional expectation is injective and preserves the bound. -/
theorem low_subspace {v h p q c r : ℝ} (hv : 0 < v) (hh : h ≤ v)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hr : c*r < 1)
    (form : v-h+q ≤ c*p) (low : p ≤ r*v) :
    0 < h ∧ q ≤ c*r*h := by
  have ht := mul_le_mul_of_nonneg_left low hc
  have h1 : v-h+q ≤ c*r*v := by linarith only [form, ht]
  constructor
  · linarith only [h1, hq, mul_lt_mul_of_pos_right hr hv]
  · linarith only [h1, mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr hh)]

/-- Orthogonal diagonal probes reduce the loss in their mixed overlap.
    u and v are the two centered density ratios, each weighted by
    the square root of its thermal population. -/
theorem diagonal_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {ρ : ℝ} (hr : 0 ≤ ρ)
    (probes : ∀ f : E, (inner ℝ f u)^2 + (inner ℝ f v)^2 ≤ ρ * ‖f‖^2) :
    -2 * inner ℝ u v ≤ ρ := by
  have h := probes (u-v)
  have h1 : inner ℝ (u-v) u - inner ℝ (u-v) v = ‖u-v‖^2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have h2 : ‖u-v‖^2 ≤ 2*ρ := by
    by_contra! hn
    have h3 : 0 < ‖u-v‖^2 := lt_of_le_of_lt (by positivity) hn
    have h4 := mul_lt_mul_of_pos_right hn h3
    have h5 := sq_nonneg (inner ℝ (u-v) u + inner ℝ (u-v) v)
    have h6 := congrArg (fun x : ℝ => x^2) h1
    linarith only [h, h4, h5, h6]
  have hplus := norm_add_sq_real u v
  have hminus := norm_sub_sq_real u v
  linarith only [hplus, hminus, h2, sq_nonneg ‖u+v‖]

/-- The off-diagonal transfer matrix entries both occur in the
    reflected covariance. This gives the constant one. -/
theorem wall_bound {ρ w J : ℝ} (hr : 0 ≤ ρ) (diag : -2*(w*(J-1)) ≤ ρ)
    (hn : 0 ≤ J) (mixed : 2*w*J^2 ≤ ρ*J) : w ≤ ρ := by
  have h : 2*w*J ≤ ρ := by
    rcases hn.eq_or_lt with hj|hj
    · rw [← hj, mul_zero]
      exact hr
    · apply le_of_mul_le_mul_right _ hj
      linarith only [mixed]
  linarith only [h, diag]

/-- The trace remainder is bounded using the half-period trace
    and the same maximal wall correlation, once per eigenvalue. -/
theorem trace_tail {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    {z ρ : ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (test : ∀ i ∈ s, z*b i ≤ ρ) :
    z * ∑ i ∈ s, (b i)^2 ≤ ρ * ∑ i ∈ s, b i := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (test i hi) (hb i hi)

/-- Summing the off-diagonal terms for a family of colors uses
    the number of colors, not the number of spin chains. -/
theorem colors {ι : Type*} [Fintype ι] (a : ι → ℝ) (B : ι → ι → ℝ)
    {ε : ℝ}
    (hd : ∀ i, B i i = a i)
    (hc : ∀ i j, i ≠ j → 2 * B i j ≤ ε*(a i+a j)) :
    ∑ i, ∑ j, B i j ≤ (1 + ((Fintype.card ι : ℝ)-1) * ε) * ∑ i, a i := by
  have e (i j : ι) : 2*B i j ≤ ε*(a i+a j) +
      (if i = j then 2*(1-ε)*a i else 0) := by
    by_cases h : i = j
    · subst j
      rw [hd, if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg h, add_zero]
      exact hc i j h
  have t := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => e i j))
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ,
    if_true, sum_const, card_univ, nsmul_eq_mul] at t
  linarith only [t]
end WilsonOrbit
#print axioms WilsonOrbit.low_subspace
#print axioms WilsonOrbit.diagonal_pair
#print axioms WilsonOrbit.wall_bound
#print axioms WilsonOrbit.trace_tail
#print axioms WilsonOrbit.colors
