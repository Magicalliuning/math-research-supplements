import Mathlib.Tactic

/-! Original-period magnetic susceptibility at the electric endpoint. -/
namespace YangMillsThermalResponse
open scoped BigOperators

/-- Sum the top/lower cross terms after reflecting the insertion time of
the reverse matrix element. -/
theorem mixed_response (r : ℝ) (P : ℕ) :
    (1-r)*(∑ t ∈ Finset.range P, (r^t+r^(t+1)))=(1+r)*(1-r^P) := by
  induction P with
  | zero => simp
  | succ n h => rw [Finset.sum_range_succ,mul_add,h]; simp only [pow_succ]; ring

/-- The trace over pairs of lower states is bounded by twice the lower
heat trace times the common row/column squared norm bound. -/
theorem lower_trace {ι : Type*} [Fintype ι] (l : ι → ℝ) (M : ι → ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i j, 0 ≤ M i j) {B : ℝ}
    (row : ∀ i, (∑ j, M i j) ≤ B) (col : ∀ j, (∑ i, M i j) ≤ B)
    (u v : ℕ) :
    (∑ i, ∑ j, l i^u*l j^v*M i j) ≤ 2*B*∑ i, l i^(u+v) := by
  have elt (i j : ι) : l i^u*l j^v ≤ l i^(u+v)+l j^(u+v) := by
    rcases le_total (l i) (l j) with h|h
    · have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl i) h u) (pow_nonneg (hl j) v)
      rw [← pow_add] at h'
      linarith [pow_nonneg (hl i) (u+v)]
    · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl j) h v) (pow_nonneg (hl i) u)
      rw [← pow_add] at h'
      linarith [pow_nonneg (hl j) (u+v)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (elt i j) (hm i j)
  simp_rw [add_mul,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => l j^(u+v)*M i j)] at h
  simp_rw [← Finset.mul_sum] at h
  have r := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row i) (pow_nonneg (hl i) (u+v))
  have c := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (col i) (pow_nonneg (hl i) (u+v))
  rw [← Finset.sum_mul] at r c
  linarith [mul_comm B (∑ i, l i^(u+v))]

/-- A translate through a multiple of D cannot be one lattice step, even
after winding around the original side ell*D. -/
theorem no_unit_translate (D ell h k : ℤ) (hd : 2 ≤ D) :
    D*h + (ell*D)*k ≠ 1 ∧ D*h + (ell*D)*k ≠ -1 := by
  have base (n : ℤ) : D*n ≠ 1 := by
    by_cases hn : n ≤ 0
    · have hn' := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ D) hn
      omega
    · have hn' := mul_nonneg (by omega : 0 ≤ D) (show 0 ≤ n-1 by omega)
      intro he
      nlinarith
  constructor
  · convert base (h+ell*k) using 1
    ring
  · intro he
    apply base (-(h+ell*k))
    linarith only [he]

theorem heat_coefficient :
    ((2/10:ℝ)-2*(2/6)+((2/3)/4+3*(2/7)/4-2/6)*12)/4 = 11/420 := by norm_num

end YangMillsThermalResponse
