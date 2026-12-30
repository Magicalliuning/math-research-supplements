import Mathlib.Tactic

namespace Erdos564SparseWitness

open Finset

/-- If repeated blocks occupy distinct classes, only their extras can add to
the top template's clique capacity. -/
theorem capacity {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : Finset I) (size : I → ℕ) (cls : I → J) (classes : Finset J) (u : ℕ)
    (positive : ∀ i ∈ s, 1 ≤ size i) (bounded : ∀ i ∈ s, size i ≤ u)
    (maps : ∀ i ∈ s, cls i ∈ classes)
    (separate : ∀ i ∈ s, ∀ j ∈ s, 1 < size i → 1 < size j → cls i = cls j → i = j) :
    ∑ i ∈ s, size i ≤ s.card + classes.card * (u-1) := by
  let r := s.filter fun i => 1 < size i
  have count : r.card ≤ classes.card := by
    apply card_le_card_of_injOn cls
    · intro i hi
      exact maps i (mem_filter.mp hi).1
    · intro i hi j hj eq
      exact separate i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq
  have expand : ∑ i ∈ s, size i = ∑ i ∈ s, (1 + (size i - 1)) := by
    apply sum_congr rfl
    intro i hi
    have := positive i hi
    omega
  rw [expand, sum_add_distrib]
  simp only [sum_const, smul_eq_mul, mul_one]
  apply Nat.add_le_add_left
  calc
    ∑ i ∈ s, (size i - 1) = ∑ i ∈ r, (size i - 1) := by
      rw [show r = s.filter (fun i => 1 < size i) from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> omega
    _ ≤ ∑ _i ∈ r, (u-1) := sum_le_sum fun i hi =>
      Nat.sub_le_sub_right (bounded i (mem_filter.mp hi).1) 1
    _ ≤ classes.card * (u-1) := by
      simpa only [sum_const, smul_eq_mul] using Nat.mul_le_mul_right (u-1) count

/-- Count pairs of red triples based at a low-codegree point pair.
The doubled count avoids division by two. -/
theorem light_collisions {P : Type*} (s : Finset P) (degree : P → ℕ) (limit : ℕ)
    (light : ∀ p ∈ s, degree p ≤ limit) :
    2 * (∑ p ∈ s, (degree p).choose 2) ≤ limit * (∑ p ∈ s, degree p) := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  have h : degree p * (degree p - 1) ≤ degree p * limit :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (light p hp))
  rw [Nat.choose_two_right, Nat.mul_comm limit]
  omega

def gridArrow (x y : ℕ × ℕ) : Prop :=
  if x.1 = y.1 then x.2 < y.2
  else if x.2 = y.2 then y.1 < x.1
  else x.1 < y.1

/-- Every positive corner of the grid is a directed cycle. -/
theorem grid_cycle {i j r c : ℕ} (row : i < r) (col : j < c) :
    gridArrow (i,j) (i,c) ∧ gridArrow (i,c) (r,j) ∧ gridArrow (r,j) (i,j) := by
  simp [gridArrow, row.ne, row.ne', col.ne', row, col]

/-- A projected blue triangle with no source cannot meet a repeated block.
With at most two projected blocks, only one of them can repeat. -/
theorem grid_blue_capacity {I : Type*} [DecidableEq I]
    (s : Finset I) (size : I → ℕ) (arrow : I → I → Prop)
    (top : s.card ≤ 3)
    (pos : ∀ i ∈ s, 1 ≤ size i) (bottom : ∀ i ∈ s, size i ≤ 3)
    (oriented : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬(arrow i j ∧ arrow j i))
    (repeat_out : ∀ i ∈ s, 1 < size i → ∀ j ∈ s, i ≠ j → arrow i j)
    (no_source : s.card = 3 → ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬arrow i j) :
    ∑ i ∈ s, size i ≤ 4 := by
  classical
  by_cases h : s.card = 3
  · have all_one (i) (hi : i ∈ s) : size i ≤ 1 := by
      by_contra! large
      obtain ⟨j, hj, ne, hn⟩ := no_source h i hi
      exact hn (repeat_out i hi large j hj ne)
    calc
      ∑ i ∈ s, size i ≤ ∑ _i ∈ s, 1 := sum_le_sum all_one
      _ ≤ 4 := by simp [h]
  · have cap := capacity s size (fun _ => ()) {()} 3 pos bottom
        (fun _ _ => by simp) (by
          intro i hi j hj ri rj _
          by_contra ne
          exact oriented i hi j hj ne
            ⟨repeat_out i hi ri j hj ne, repeat_out j hj rj i hi (Ne.symm ne)⟩)
    simp only [card_singleton, one_mul] at cap
    omega

/-- An observed set with blue pieces in each group can be made blue by
deleting one vertex from each listed obstruction. -/
theorem delete_obstructions {V : Type*} [DecidableEq V]
    (sample cuts : Finset V) (red : Finset (Finset V)) (k : ℕ)
    (hit : ∀ e ∈ red, e ⊆ sample → ∃ x ∈ e, x ∈ cuts)
    (avoid : ∀ t ⊆ sample, (∀ e ∈ red, ¬e ⊆ t) → t.card < k) :
    sample.card < k + cuts.card := by
  have blue : ∀ e ∈ red, ¬e ⊆ sample \ cuts := by
    intro e he sub
    obtain ⟨x, hx, hcut⟩ := hit e he (sub.trans sdiff_subset)
    exact (mem_sdiff.mp (sub hx)).2 hcut
  have small := avoid (sample \ cuts) sdiff_subset blue
  have card := card_sdiff_add_card_inter sample cuts
  have common : (sample ∩ cuts).card ≤ cuts.card := card_le_card inter_subset_right
  omega

/-- Choose weak and strong disjoint group pairs so the top blue capacity
stays strictly below k, including ties at the two transition points. -/
theorem group_pair_budget (k g : ℕ) (large : 128 ≤ k) (range_g : 5*g ≤ 3*k) :
    let d := 3*g+1-k
    let w := min (g/2) ((d+1)/2)
    let s := d-2*w
    2*w ≤ g ∧ s ≤ w ∧ 3*g < k+2*w+s ∧
    (s > 0 → 2*g+2 ≥ k+s) ∧ 3*(1+g/2)+k/32 < k := by
  dsimp only
  rw [Nat.min_def]
  split <;> omega

end Erdos564SparseWitness
