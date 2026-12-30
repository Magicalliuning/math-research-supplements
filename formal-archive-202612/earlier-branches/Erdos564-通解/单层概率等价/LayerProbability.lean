import Mathlib.Tactic

namespace LayerProbability
open Finset

/-- Taking the smaller of two candidate counts. -/
theorem separate (x y m D : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ D) (uy : y ≤ D) (top : m ≤ x*y) (bottom : x*y ≤ m+x) :
    (min x y)^2 ≤ m+x ∧ m ≤ D*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    constructor
    · nlinarith
    · nlinarith
  · rw [min_eq_right h]
    constructor
    · nlinarith
    · nlinarith

/-- For a clique the contribution is twice the edge count divided by x. -/
theorem clique (x m D : ℝ) (hx : 0 < x) (hm : 0 ≤ m)
    (ux : x ≤ D) (top : m ≤ x^2) :
    (m/x)^2 ≤ m ∧ m ≤ D*(m/x) := by
  constructor
  · rw [div_pow, div_le_iff₀ (by positivity), pow_two m]
    exact mul_le_mul_of_nonneg_left top hm
  · rw [← mul_div_assoc, le_div_iff₀ hx, mul_comm m x]
    exact mul_le_mul_of_nonneg_right ux hm

/-- The local second moment and the linear estimate have opposite directions. -/
theorem count {α : Type*} (s : Finset α) (z m e : α → ℝ) (D : ℝ)
    (h : ∀ p ∈ s, (z p)^2 ≤ m p+e p ∧ m p ≤ D*z p) :
    (∑ p ∈ s, z p)^2 ≤ (s.card : ℝ)*((∑ p ∈ s, m p)+(∑ p ∈ s, e p)) ∧
    (∑ p ∈ s, m p) ≤ D * (∑ p ∈ s, z p) := by
  constructor
  · have b := sum_le_sum (s := s) (f := fun p => z p ^ 2)
      (g := fun p => m p + e p) (fun p hp => (h p hp).1)
    rw [sum_add_distrib] at b
    have c := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) z
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at c
    exact c.trans (mul_le_mul_of_nonneg_left b (by positivity))
  · rw [mul_sum]
    exact sum_le_sum fun p hp => (h p hp).2

/-- Propagation with a possible unit loss from a diagonal collision. -/
theorem iterate (t n : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (r : ℕ → ℝ) (start : r 0 = n) (k : ℕ)
    (h : ∀ j < k, t*r j ≤ 1+r (j+1)) :
    n*t^k - k ≤ r k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    have a := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have b := h k (by omega)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left a ht, mul_le_mul_of_nonneg_left ht'
      (Nat.cast_nonneg (α := ℝ) k)]

/-- Exact propagation for the clique kernel, starting after the first pair. -/
theorem exactChain (t n : ℝ) (ht : 0 ≤ t)
    (r : ℕ → ℝ) (start : r 0 = n) (k : ℕ)
    (h : ∀ j < k, t*r j ≤ r (j+1)) : n*t^k ≤ r k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ t]
    exact (mul_le_mul_of_nonneg_left (ih fun j hj =>
      h j (Nat.lt_succ_of_lt hj)) ht).trans (h k (by omega))

/-- Exponent from multiplying the successive square bounds. -/
theorem exponent (k : ℕ) : (∑ j ∈ range k, 2*j) = k*(k-1) := by
  rw [← mul_sum, sum_range_id]
  have d : 2 ∣ k*(k-1) := by
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · have b : 2 ∣ k-1 := by obtain ⟨a,ha⟩ := h; omega
      exact dvd_mul_of_dvd_right b _
  exact Nat.mul_div_cancel' d

#print axioms separate
#print axioms clique
#print axioms count
#print axioms iterate
#print axioms exactChain
#print axioms exponent
end LayerProbability
