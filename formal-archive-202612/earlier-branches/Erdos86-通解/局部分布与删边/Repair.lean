import Mathlib.Tactic

/-! Finite counting steps in the parity lift and the sharp repair cost. -/
namespace E86Repair
noncomputable section
open Finset

/-- Retaining an arbitrary admissible set of edges in each active fibre. -/
theorem fibre_lower {I : Type*} [Fintype I] (w retained : I → ℝ) (a : ℝ)
    (cap : ∀ i, retained i ≤ w i * a) :
    (∑ i, w i) * (1-a) ≤ (∑ i, w i) - ∑ i, retained i := by
  have h := sum_le_sum (s := univ) (fun i _ => cap i)
  rw [← sum_mul] at h
  linarith

theorem fibre_exact {I : Type*} [Fintype I] (w : I → ℝ) (a : ℝ) :
    (∑ i, w i) - (∑ i, w i * a) = (∑ i, w i) * (1-a) := by
  rw [← sum_mul]
  ring

/-- Average number of edges surviving an edge-transitive random intersection. -/
theorem intersect {I J : Type*} [Fintype I] [Fintype J]
    (g : I → ℝ) (keep : J → I → ℝ) (w : J → ℝ) (a : ℝ)
    (marginal : ∀ i, ∑ j, w j * keep j i = a) :
    ∑ j, w j * (∑ i, g i * keep j i) = (∑ i, g i)*a := by
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← marginal i, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem select {J : Type*} [Fintype J] [Nonempty J]
    (w score : J → ℝ) (v : ℝ) (h : ∀ j, 0 < w j) (hw : ∑ j, w j = 1)
    (hm : ∑ j, w j*score j = v) : ∃ j, v ≤ score j := by
  by_contra! hbad
  have hlt := sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => mul_lt_mul_of_pos_left (hbad j) (h j))
  rw [hm, ← sum_mul, hw, one_mul] at hlt
  exact lt_irrefl v hlt

/-- Every active fibre contributes the same number of squares per edge. -/
theorem squares (r n t : ℝ) (hn : 1 < n)
    (s : ℝ) (count : 4*s = r*(t-1)) :
    s / ((n-1)/4) = r*(t-1)/(n-1) := by
  have hp : n-1 ≠ 0 := by linarith
  rw [← count]
  field_simp

/-- Error for putting a fixed number of test axes in different classes. -/
theorem collision (m t : ℝ) (h : 1 ≤ m) (ht : 1 < m*t) :
    (t-1)/(m*t-1) ≤ 1/m := by
  rw [div_le_div_iff₀ (by linarith : 0<m*t-1) (by linarith : 0<m)]
  nlinarith

/-- Removing the small colour classes in the infinite-model lower bound. -/
theorem large_classes {I : Type*} [Fintype I] (w r : I → ℝ)
    (n t a : ℝ) (hn : 0 < n) (ht : 0 ≤ t)
    (hb : a ≤ 1)
    (cost : ∀ i, 0 ≤ r i) (cap : ∀ i, t ≤ w i → w i * (1-a) ≤ r i) :
    ((∑ i, w i) - Fintype.card I * t) * (1-a) / n ≤ (∑ i, r i) / n := by
  apply div_le_div_of_nonneg_right _ hn.le
  rw [show (Fintype.card I:ℝ) * t = ∑ _i : I, t by simp,
    ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : t ≤ w i
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : w i - t ≤ w i)
      (by linarith : 0 ≤ 1-a)) (cap i h)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith : w i - t ≤ 0)
      (by linarith : 0 ≤ 1-a)) (cost i)

end
end E86Repair
#print axioms E86Repair.fibre_lower
#print axioms E86Repair.fibre_exact
#print axioms E86Repair.intersect
#print axioms E86Repair.select
#print axioms E86Repair.squares
#print axioms E86Repair.collision
#print axioms E86Repair.large_classes
