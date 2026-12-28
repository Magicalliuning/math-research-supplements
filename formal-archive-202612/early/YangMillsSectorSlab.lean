import Mathlib.Tactic

/-! Thermal transitions in a hard energy-momentum window, with source-slab
moments taken on the same periodic box. Powers need no division by an eigenvalue. -/
namespace YangMillsSectorSlab
open scoped BigOperators
noncomputable section

theorem split_power {l x t : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) (ht : 0 < t)
    (b h k : ℕ) : l^(b+h*k)*x ≤ t*l^(b+h*(k+1)) + l^b*x^(k+1)/t^k := by
  have hpos : 0 < t^k := pow_pos ht _
  have id : l^(b+h*k)*(t*l^h) = t*l^(b+h*(k+1)) := by
    simp only [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,pow_add]
    ring
  by_cases H : x ≤ t*l^h
  · exact (mul_le_mul_of_nonneg_left H (pow_nonneg hl _)).trans
      (by rw [id]; exact le_add_of_nonneg_right (by positivity))
  · have hk := pow_le_pow_left₀ (mul_nonneg ht.le (pow_nonneg hl h)) (le_of_not_ge H) k
    have key : (l^(b+h*k)*x)*t^k ≤ l^b*x^(k+1) := by
      calc
        _ = (l^b*x)*(t*l^h)^k := by rw [pow_add,pow_mul,mul_pow]; ring
        _ ≤ (l^b*x)*x^k := mul_le_mul_of_nonneg_left hk (mul_nonneg (pow_nonneg hl _) hx)
        _ = _ := by rw [pow_succ]; ring
    exact ((le_div_iff₀ hpos).2 key).trans (le_add_of_nonneg_left (by positivity))

variable {ι : Type*} [Fintype ι]

/-- b is the unused time after stacking k+1 pairs of source slabs of
combined thickness h. The ordinary period is b+h*(k+1). -/
theorem sector_moment (C : Finset ι) (l x : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) (b h k : ℕ) :
    (∑ i ∈ C, l i^(b+h*k)*x i) ≤
      t*(∑ i ∈ C, l i^(b+h*(k+1))) + (∑ i, l i^b*x i^(k+1))/t^k := by
  calc
    _ ≤ ∑ i ∈ C, (t*l i^(b+h*(k+1)) + l i^b*x i^(k+1)/t^k) :=
      Finset.sum_le_sum fun i _ => split_power (hl i) (hx i) ht b h k
    _ = _ + (∑ i ∈ C, l i^b*x i^(k+1))/t^k := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_div]
    _ ≤ _ := by
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ (pow_pos ht _).le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun i _ _ => mul_nonneg (pow_nonneg (hl i) _) (pow_nonneg (hx i) _))

/-- Split transitions at their two endpoints. An admissible transition
outside the initial exceptional sector must land in the final sector. -/
theorem endpoint_split [DecidableEq ι] (C F : Finset ι) (hit : ι → ι → Bool)
    (w : ι → ℝ) (m : ι → ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i j, 0 ≤ m i j)
    {B : ℝ} (hB : 0 ≤ B) (dest : ∀ i j, hit i j = true → i ∉ C → j ∈ F)
    (balance : ∀ i j, hit i j = true → w i ≤ B*w j) :
    (∑ i, ∑ j, if hit i j then w i*m i j else 0) ≤
      (∑ i ∈ C, w i * ∑ j, m i j) + B*(∑ j ∈ F, w j * ∑ i, m i j) := by
  classical
  have each (i j) :
      (if hit i j then w i*m i j else 0) ≤
      (if i ∈ C then w i*m i j else 0) + (if j ∈ F then B*(w j*m i j) else 0) := by
    by_cases hh : hit i j = true
    · by_cases hi : i ∈ C
      · simp only [hh,hi,if_true]
        have hval := mul_nonneg hB (mul_nonneg (hw j) (hm i j))
        have hz : 0 ≤ (if j ∈ F then B*(w j*m i j) else 0) := by split <;> positivity
        linarith
      · have hj := dest i j hh hi
        simp only [hh,hi,hj,if_true,if_false,zero_add]
        calc
          _ ≤ (B*w j)*m i j := mul_le_mul_of_nonneg_right (balance i j hh) (hm i j)
          _ = _ := by ring
    · simp only [hh]
      have pos1 := mul_nonneg (hw i) (hm i j)
      have pos2 := mul_nonneg hB (mul_nonneg (hw j) (hm i j))
      apply add_nonneg <;> split <;> positivity
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j))).trans ?_
  simp_rw [Finset.sum_add_distrib]
  apply le_of_eq
  congr 1
  · have term (i : ι) : (∑ j, if i ∈ C then w i*m i j else 0) =
        if i ∈ C then w i*(∑ j, m i j) else 0 := by
      by_cases h : i ∈ C <;> simp [h,Finset.mul_sum]
    simp_rw [term]
    simp
  · rw [Finset.sum_comm]
    have term (j : ι) : (∑ i, if j ∈ F then B*(w j*m i j) else 0) =
        if j ∈ F then B*(w j*∑ i, m i j) else 0 := by
      by_cases h : j ∈ F <;> simp [h,Finset.mul_sum]
    simp_rw [term]
    simp [Finset.mul_sum]
/-- Both thermal prices use the partition function at the original period.
After dividing by that partition function, the remaining terms are
bounded by ordinary stacked source and reflected-source moments. -/
theorem window_budget [DecidableEq ι] (C F : Finset ι) (hit : ι → ι → Bool)
    (l : ι → ℝ) (m : ι → ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i j, 0 ≤ m i j)
    (b h k : ℕ) {s t B : ℝ} (hs : 0 < s) (ht : 0 < t) (hB : 0 ≤ B)
    (dest : ∀ i j, hit i j = true → i ∉ C → j ∈ F)
    (balance : ∀ i j, hit i j = true → l i^(b+h*k) ≤ B*l j^(b+h*k)) :
    (∑ i, ∑ j, if hit i j then l i^(b+h*k)*m i j else 0) ≤
      (s*(∑ i ∈ C, l i^(b+h*(k+1))) + (∑ i, l i^b*(∑ j, m i j)^(k+1))/s^k) +
      B*(t*(∑ j ∈ F, l j^(b+h*(k+1))) + (∑ j, l j^b*(∑ i, m i j)^(k+1))/t^k) := by
  have e := endpoint_split C F hit (fun i => l i^(b+h*k)) m
    (fun i => pow_nonneg (hl i) _) hm hB dest balance
  exact e.trans (add_le_add
    (sector_moment C l (fun i => ∑ j, m i j) hl
      (fun i => Finset.sum_nonneg (fun j _ => hm i j)) hs b h k)
    (mul_le_mul_of_nonneg_left (sector_moment F l (fun j => ∑ i, m i j) hl
      (fun j => Finset.sum_nonneg (fun i _ => hm i j)) ht b h k) hB))

end
end YangMillsSectorSlab
