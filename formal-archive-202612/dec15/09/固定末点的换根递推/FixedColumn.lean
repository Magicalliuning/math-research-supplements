import Mathlib.Tactic
open Finset
namespace Erdos564FixedColumn

/-- Fixed last point. First average over the intermediate block, then use
the good columns to bound the number of large rows. -/
theorem row_charge {Y W : Type*} (ys : Finset Y) (ws : Finset W)
    (f : Y → W → ℝ) (e : W → ℝ) (hit : Y → ℝ)
    (t θ : ℝ) (hw : 0 < (ws.card : ℝ))
    (col : ∀ w ∈ ws, ∑ y ∈ ys, f y w ≤ (t + e w) * ys.card)
    (few : ∑ w ∈ ws, e w ≤ t * ws.card)
    (row : ∀ y ∈ ys, θ * hit y * ws.card ≤ ∑ w ∈ ws, f y w) :
    θ * (∑ y ∈ ys, hit y) ≤ 2 * t * ys.card := by
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = ∑ y ∈ ys, θ * hit y * ws.card := by rw [mul_sum, sum_mul]
    _ ≤ ∑ y ∈ ys, ∑ w ∈ ws, f y w := sum_le_sum row
    _ = ∑ w ∈ ws, ∑ y ∈ ys, f y w := sum_comm
    _ ≤ ∑ w ∈ ws, (t + e w) * ys.card := sum_le_sum col
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (α := ℝ) ys.card)]

/-- Count using fractions of the original blocks, including discarded points
with weight zero. The other child has already been excluded. -/
theorem surviving_charge {X W : Type*} (xs : Finset X) (ws : Finset W)
    (f : X → W → ℝ) (bad skip : X → ℝ)
    (p t γ : ℝ) (hw : 0 < (ws.card : ℝ)) (hg : 0 < γ)
    (col : ∀ w ∈ ws, ∑ x ∈ xs, f x w ≤ 4*t * xs.card)
    (exc : ∑ x ∈ xs, skip x ≤ 16*p * xs.card)
    (row : ∀ x ∈ xs, γ * (bad x - skip x) * ws.card ≤ ∑ w ∈ ws, f x w) :
    ∑ x ∈ xs, bad x ≤ (16*p + 4*t/γ) * xs.card := by
  have h : γ * ((∑ x ∈ xs, bad x) - ∑ x ∈ xs, skip x) ≤ 4*t * xs.card := by
    apply le_of_mul_le_mul_right _ hw
    rw [← sum_sub_distrib, mul_sum, sum_mul]
    apply (sum_le_sum row).trans
    rw [sum_comm]
    apply (sum_le_sum col).trans
    rw [sum_const, nsmul_eq_mul, mul_comm (ws.card : ℝ)]
  rw [add_mul, div_mul_eq_mul_div]
  have h' : (∑ x ∈ xs, bad x) - ∑ x ∈ xs, skip x ≤ 4*t * xs.card / γ :=
    (le_div_iff₀ hg).2 (by rwa [mul_comm])
  linarith

theorem no_trigger (p t γ A : ℝ)
    (ht : 0 < t) (hp : p ≤ t) (hA : 32 + 8/γ < A) :
    16*p + 4*t/γ < A*t/2 := by
  have hh := mul_lt_mul_of_pos_right hA ht
  rw [add_mul, div_mul_eq_mul_div] at hh
  rw [mul_div_assoc] at hh ⊢
  linarith

/-- First-trigger union bound. -/
theorem column_induction (u : ℕ → ℝ) (p A θ : ℝ)
    (hp : 0 < p) (ha : 1 + (8 + 3/θ) ≤ A) (ha' : 1 ≤ A)
    (base : u 0 = 0)
    (step : ∀ n, u (n+1) ≤ u n + 8*p + (3/θ) * (A^n*p)) (h : ℕ) :
    u h ≤ A^h*p - p := by
  induction h with
  | zero => simp [base]
  | succ n ih =>
    have ht : p ≤ A^n*p := le_mul_of_one_le_left hp.le (one_le_pow₀ ha')
    have he := mul_le_mul_of_nonneg_right ha (hp.le.trans ht)
    rw [pow_succ]
    linarith [step n]

#print axioms row_charge
#print axioms surviving_charge
#print axioms no_trigger
#print axioms column_induction
end Erdos564FixedColumn
