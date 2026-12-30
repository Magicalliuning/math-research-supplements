import Mathlib.Tactic

namespace PrefixMass
open Finset

/-- Each of the b occupied cells contributes a baseline one. Collisions
are largest when all excess mass is in one cell. -/
theorem cross {I : Type*} (S : Finset I) (mass : I → ℕ) (r b : ℕ)
    (size : S.card = b) (total : ∑ i ∈ S, mass i = r)
    (occ : ∀ i ∈ S, 1 ≤ mass i) :
    (b-1)*r + ∑ i ∈ S, (mass i)^2 ≤ r^2 := by
  by_cases h : b = 0
  · have hz : S = ∅ := card_eq_zero.mp (by omega)
    simp [hz,h]
  have maxmass : ∀ i ∈ S, mass i + b ≤ r+1 := by
    classical
    intro i hi
    have a : ∑ _ ∈ S.erase i, 1 ≤ ∑ j ∈ S.erase i, mass j :=
      sum_le_sum (fun j hj => occ j (mem_of_mem_erase hj))
    rw [sum_const,card_erase_of_mem hi,smul_eq_mul,mul_one,size] at a
    have u := sum_erase_add _ mass hi
    omega
  have point : ∀ i ∈ S, (mass i)^2 + (b-1)*mass i ≤ r*mass i := by
    intro i hi
    have z : mass i + (b-1) ≤ r := by have := maxmass i hi; omega
    nlinarith [Nat.mul_le_mul_right (mass i) z]
  have u := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,total] at u
  nlinarith

/-- Bad choices may depend on the entire prefix of the ordered tuple.
A union bound is enough to select an admissible block. -/
theorem avoid {V : Type*} [DecidableEq V] (F : Finset V)
    (d t : ℕ) (bad : ℕ → Finset V)
    (cap : ∀ i ∈ range d, (bad i).card ≤ t)
    (many : d*t < F.card) :
    ∃ z ∈ F, ∀ i < d, z ∉ bad i := by
  have c := (card_biUnion_le (s := range d) (t := bad)).trans (sum_le_sum cap)
  rw [sum_const, card_range, smul_eq_mul] at c
  by_contra! h
  have sub : F ⊆ (range d).biUnion bad := by
    intro z hz
    obtain ⟨i,hi,e⟩ := h z hz
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,e⟩
  have := card_le_card sub
  omega

#print axioms cross
#print axioms avoid
end PrefixMass
