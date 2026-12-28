import Mathlib.Tactic

namespace Erdos564MiddleLinks
open Finset

/-- One cut on a fixed permutation leaves either all the low half or
    none of the high half. -/
theorem half {V : Type*} (level : V → ℕ) (L R : Set V) (m j : ℕ)
    (lo : ∀ x ∈ L, level x < m) (hi : ∀ x ∈ R, m ≤ level x) :
    (∀ x ∈ L, level x < j) ∨ (∀ x ∈ R, ¬ level x < j) := by
  rcases le_total m j with h | h
  · exact Or.inl (fun x hx => (lo x hx).trans_le h)
  · exact Or.inr (fun x hx => not_lt.mpr (h.trans (hi x hx)))

/-- On a selected path, a triple either starts with two members of one
    batch or reads the condition inherited from a strictly earlier batch. -/
theorem path {V : Type*} [LinearOrder V] (F : V → V → V → Bool)
    (part : V → ℕ) (col : ℕ → Bool) (P : Set V)
    (chron : ∀ x ∈ P, ∀ y ∈ P, x < y → part x ≤ part y)
    (localFace : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x < y → y < z →
      part x = part y → F x y z = col (part x))
    (sent : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x < y → y < z →
      part x < part y → F x y z = col (part x))
    (c : Bool) (oneColour : ∀ x ∈ P, col (part x) = c) :
    ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x < y → y < z → F x y z = c := by
  intro x hx y hy z hz xy yz
  rw [← oneColour x hx]
  rcases (chron x hx y hy xy).eq_or_lt with h | h
  · exact localFace x hx y hy z hz xy yz h
  · exact sent x hx y hy z hz xy yz h

/-- Directed edge counting, with strict direction used exactly once. -/
theorem large_out {V : Type*} (U : Finset V) (deg : V → ℝ) (m : ℝ)
    (nonempty : U.Nonempty) (total : U.card * m ≤ ∑ v ∈ U, deg v) :
    ∃ v ∈ U, m ≤ deg v := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty nonempty h
  simp only [sum_const, nsmul_eq_mul] at hs
  exact (not_lt.mpr total) hs

/-- Hereditary lower density of a fixed word controls the number of
    middle vertices with small forward degree in that word. -/
theorem few_bad {V : Type*} (U : Finset V) (n : ℕ) (hn : 2 ≤ n)
    (δ : ℝ) (pos : 0 ≤ δ) (deg : Finset V → V → ℝ)
    (mono : ∀ W ⊆ U, ∀ x ∈ W, deg W x ≤ deg U x)
    (many : ∀ W ⊆ U, n ≤ W.card →
      δ * W.card * (W.card - 1 : ℝ) / 2 ≤ ∑ x ∈ W, deg W x) :
    (U.filter (fun x => deg U x < δ * n / 4)).card < n := by
  classical
  by_contra! h
  let W := U.filter (fun x => deg U x < δ * n / 4)
  have hcard : n ≤ W.card := h
  have sub : W ⊆ U := filter_subset _ _
  have ne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,big⟩ := large_out W (deg W) (δ * n / 4) ne (by
    apply le_trans _ (many W sub hcard)
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have wc : (n : ℝ) ≤ W.card := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ 2 * W.card - 2 - n := by linarith
    have mul := mul_nonneg (mul_nonneg pos (Nat.cast_nonneg (α := ℝ) W.card)) h0
    nlinarith only [mul])
  exact (not_lt.mpr (big.trans (mono W sub x hx))) (mem_filter.mp hx).2

#print axioms half
#print axioms path
#print axioms large_out
#print axioms few_bad
end Erdos564MiddleLinks
