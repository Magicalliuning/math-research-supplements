import Mathlib.Tactic

namespace Erdos564GuardedProduct

open Finset

/-- The normal product has at most one repeated block. A repeated block
restricts the other occupied blocks to a monochromatic rooted support. -/
theorem capacity {ι : Type*} [DecidableEq ι] (s : Finset ι) (size : ι → ℕ)
    (n : ℕ) (large : 3 ≤ n) (top : s.card ≤ 4)
    (inside : ∀ i ∈ s, size i < n)
    (single : ∀ i ∈ s, ∀ j ∈ s, 1 < size i → 1 < size j → i = j)
    (rooted : ∀ i ∈ s, 1 < size i → s.card ≤ 3) :
    (∑ i ∈ s, size i) < n+2 := by
  by_cases repeated : ∃ i ∈ s, 1 < size i
  · obtain ⟨i, hi, mult⟩ := repeated
    have small : ∀ j ∈ s.erase i, size j ≤ 1 := by
      intro j hj
      obtain ⟨ne, mem⟩ := mem_erase.mp hj
      by_contra! hj'
      exact ne (single j mem i hi hj' mult)
    have total : (∑ j ∈ s.erase i, size j) ≤ (s.erase i).card := by
      simpa using sum_le_sum small
    have original := sum_erase_add s size hi
    have pieces := rooted i hi mult
    have inner := inside i hi
    rw [card_erase_of_mem hi] at total
    omega
  · push Not at repeated
    have cap : (∑ i ∈ s, size i) ≤ s.card := by simpa using sum_le_sum repeated
    omega

/-- One occupied block may repeat since arrows between two different
blocks cannot agree in both directions. -/
theorem repeated_unique {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    (arrow : ι → ι → Prop)
    (antisymmetric : ∀ i j, i ≠ j → ¬(arrow i j ∧ arrow j i))
    (out : ∀ i ∈ s, 1 < size i → ∀ j ∈ s, j ≠ i → arrow i j) :
    ∀ i ∈ s, ∀ j ∈ s, 1 < size i → 1 < size j → i = j := by
  intro i hi j hj largeI largeJ
  by_contra ne
  exact antisymmetric i j ne ⟨out i hi largeI j hj (Ne.symm ne), out j hj largeJ i hi ne⟩

#print axioms capacity
#print axioms repeated_unique

/-- `left` colours two vertices on the left and one on the right; `right`
colours the other distribution. Equal restricted links have a split partition. -/
theorem equal_links_split {A B : Type*}
    (left : A → A → B → Bool) (right : A → B → B → Bool)
    (y z : B) (different : y ≠ z)
    (guard : ∀ a a' b b' c, a ≠ a' → b ≠ b' →
      left a a' b = c → left a a' b' = c →
      right a b b' = c → right a' b b' ≠ c)
    (same : ∀ a a', left a a' y = left a a' z) :
    ∃ part : A → Bool, ∀ a a', a ≠ a' → part a = part a' →
      left a a' y = part a := by
  refine ⟨fun a => !(right a y z), ?_⟩
  intro a a' distinct parts
  have h := guard a a' y z (right a y z) distinct different
  have h' := same a a'
  cases ha : right a y z <;> cases hb : right a' y z <;>
    cases hc : left a a' y <;> simp_all

/-- The constant-colour, constant-part coincidence graph is rectangle free. -/
theorem no_mutual_rectangle {A B : Type*}
    (left : A → A → B → Bool) (right : A → B → B → Bool)
    (tagL tagR : A → B → Bool) (a a' : A) (b b' : B) (c : Bool)
    (guard : ¬(left a a' b = c ∧ left a a' b' = c ∧
      right a b b' = c ∧ right a' b b' = c))
    (forceL : ∀ y, tagL a y = c → tagL a' y = c → left a a' y = c)
    (forceR : ∀ x, tagR x b = c → tagR x b' = c → right x b b' = c) :
    let agrees := fun x y => tagL x y = c ∧ tagR x y = c
    ¬(agrees a b ∧ agrees a b' ∧ agrees a' b ∧ agrees a' b') := by
  dsimp only
  rintro ⟨ab, ab', a'b, a'b'⟩
  exact guard ⟨forceL b ab.1 a'b.1, forceL b' ab'.1 a'b'.1,
    forceR a ab.2 ab'.2, forceR a' a'b.2 a'b'.2⟩

/-- A finite weighted pigeonhole step for retaining a fibre. -/
theorem fibre_mean {I : Type*} (s : Finset I) (mass value : I → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ mass i) (total : ∑ i ∈ s, mass i = 1)
    (t : ℝ) (mean : t ≤ ∑ i ∈ s, mass i * value i) :
    ∃ i ∈ s, 0 < mass i ∧ t ≤ value i := by
  by_contra! none
  have pos : ∃ i ∈ s, 0 < mass i := by
    by_contra! nonpos
    have zero : ∑ i ∈ s, mass i = 0 :=
      sum_eq_zero fun i hi => le_antisymm (nonpos i hi) (nonneg i hi)
    linarith
  obtain ⟨i, hi, hp⟩ := pos
  have bound : (∑ j ∈ s, mass j * value j) < ∑ j ∈ s, mass j * t := by
    apply sum_lt_sum
    · intro j hj
      by_cases h : 0 < mass j
      · exact (mul_lt_mul_of_pos_left (none j hj h) h).le
      · have hz : mass j = 0 := le_antisymm (not_lt.mp h) (nonneg j hj)
        simp [hz]
    · exact ⟨i, hi, mul_lt_mul_of_pos_left (none i hi hp) hp⟩
  rw [← sum_mul, total, one_mul] at bound
  linarith

#print axioms equal_links_split
#print axioms no_mutual_rectangle
#print axioms fibre_mean

end Erdos564GuardedProduct
