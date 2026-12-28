import Mathlib

/-!
Local algebra and the power-counting estimates in the simultaneous bound.
The subspace theorem, the integral-point argument and A402459 are not formalized.
-/

namespace A402459.Budget

section
variable {R : Type*} [CommRing R]

/-- The leading and constant coefficients of the two factors, with the
    sign change in their product. The factor 4 is left uncleared. -/
theorem ends {D E d e C : R} (hd : C * d ^ 2 = D ^ 2)
    (he : C * e ^ 2 = E ^ 2) (hde : C * d * e = -(D * E)) :
    C * (e + d) ^ 2 = (E - D) ^ 2 := by
  linear_combination hd + he + 2 * hde

/-- One step of the finite preparation in (6), q = z^i with i ≥ 1. -/
theorem prep_step {F G B z p q U V W : R} (hq : q = z * p)
    (h : F - G * B = q * (G * V + B * U + z * W)) :
    F - (G + q * U) * (B + q * V) = q * z * (W - p * U * V) := by
  linear_combination h - q * U * V * hq

/-- Reduction to a single signed exponent, using the true product. -/
theorem reduce_monomial {d e P : R} (h : d * e = P) (n r : ℕ) :
    e ^ n * d ^ r = (d ^ (r - n) * e ^ (n - r)) * P ^ min n r := by
  rw [← h, mul_pow]
  rcases le_total n r with hnr | hrn
  · rw [min_eq_left hnr, Nat.sub_eq_zero_of_le hnr, pow_zero]
    calc
      _ = e ^ n * (d ^ (r - n) * d ^ n) := by rw [← pow_add, Nat.sub_add_cancel hnr]
      _ = _ := by ring
  · rw [min_eq_right hrn, Nat.sub_eq_zero_of_le hrn, pow_zero]
    calc
      _ = (e ^ (n - r) * e ^ r) * d ^ r := by rw [← pow_add, Nat.sub_add_cancel hrn]
      _ = _ := by ring
end

/-- The exact loss in the degree grading after choosing a binomial term. -/
theorem grade (k m n r u t : ℤ) :
    k - m * (n + r) - u + 2 * m * t + m * |r - n| =
    k - u - 2 * m * (min n r - t) := by
  rcases le_total n r with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right h]
    ring

/-- In a full group of 2n+1 rows the order loss per row is at most R₀. -/
theorem floor_gain (n s R₀ : ℕ) (hs : 0 < s) (hr : s ≤ R₀) :
    (2 * n + 1) * (n - R₀) ≤
        s * ∑ t ∈ Finset.range (2 * n + 1), t / s := by
  have aux : (∑ t ∈ Finset.range (2 * n + 1), t) ≤
      ∑ t ∈ Finset.range (2 * n + 1), (s * (t / s) + R₀) := by
    apply Finset.sum_le_sum
    intro t _
    have h := Nat.mod_add_div t s
    have hm := Nat.mod_lt t hs
    omega
  rw [Finset.sum_range_id, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at aux
  rw [show 2 * n + 1 - 1 = 2 * n by omega,
    show (2 * n + 1) * (2 * n) = (2 * n + 1) * n * 2 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)] at aux
  rw [Nat.mul_sub]
  omega

/-- Explicit O(n^3) error for twice the cost minus the guaranteed saving. -/
theorem ratio_error (n C R₀ : ℝ) (hn : 1 ≤ n) (hc : 0 ≤ C) (hr : 0 ≤ R₀) :
    2 * (n * (n + 1) * n ^ 2) - (n ^ 2 - C * n) * (2*n+1) * (n-R₀) ≤
    (1 + 3 * (R₀ + C)) * n ^ 3 := by
  have h : 0 ≤ (R₀+C) * n ^ 2 * (n-1) + C * R₀ * n * (2*n+1) := by
    have hn' : 0 ≤ n - 1 := by linarith
    positivity
  linarith only [h]

/-- From the sum of two orders and a bound for the shallower one. -/
theorem root_contact (a b s v : ℝ) (hs : s ≤ a + b) (hv : min a b ≤ v) :
    s - min s (2*v) / 2 ≤ max a b := by
  rcases le_total s (2*v) with h | h
  · rw [min_eq_left h]
    linarith [le_max_left a b, le_max_right a b]
  · rw [min_eq_right h]
    linarith [min_add_max a b]

#print axioms ends
#print axioms prep_step
#print axioms reduce_monomial
#print axioms grade
#print axioms floor_gain
#print axioms ratio_error
#print axioms root_contact

end A402459.Budget
