import Mathlib.Tactic
namespace Erdos564MatrixTurn
open Finset

/-- A later cut meets the union of the preceding cuts exactly where
it meets the immediately preceding one. -/
theorem adjacent {X : Type*} (S : ℕ → Set X)
    (convex : ∀ i j k, i ≤ j → j ≤ k → ∀ x, x ∈ S i → x ∈ S k → x ∈ S j)
    (n : ℕ) (x : X) (hx : x ∈ S (n+1)) :
    (∃ i ≤ n, x ∈ S i) ↔ x ∈ S n := by
  constructor
  · rintro ⟨i, le, hi⟩
    exact convex i n (n+1) le (by omega) x hi hx
  · exact fun h => ⟨n, le_rfl, h⟩

/-- Entries incident to a single earliest endpoint. -/
theorem cut_convex {V : Type*} [LinearOrder V]
    (f : V → Bool) (c : Bool) {s t : V} (_h : s ≤ t)
    (out : V → Bool)
    (fixed : ∀ y, y ≤ t → out y = f y)
    (tail : ∀ y, s < y → out y = c)
    (u : V) (su : s ≤ u) (ut : u ≤ t) :
    (∀ y, y ≤ u → out y = f y) ∧ (∀ y, u < y → out y = c) := by
  exact ⟨fun y hy => fixed y (hy.trans ut),
    fun y hy => tail y (su.trans_lt hy)⟩

theorem degree_flip {V : Type*} [DecidableEq V] (A D C : Finset V)
    {n : ℕ} (hd : C.card ≤ D.card) (hw : n + A.card ≤ (C \ D).card) :
    n ≤ ((D \ C) \ A).card := by
  have h1 := card_sdiff_add_card_inter D C
  have h2 := card_sdiff_add_card_inter C D
  have h3 := card_sdiff_add_card_inter (D \ C) A
  rw [inter_comm C D] at h2
  have h4 := card_le_card (inter_subset_right (s₁ := D \ C) (s₂ := A))
  omega

/-- The symmetric majority test is defined before the chosen endpoint. -/
theorem majority {V : Type*} (A : Finset V) (d c : V → ℕ) :
    A.card ≤ 2 * (A.filter (fun x => c x ≤ d x)).card ∨
    A.card ≤ 2 * (A.filter (fun x => d x ≤ c x)).card := by
  classical
  have h : A ⊆ A.filter (fun x => c x ≤ d x) ∪ A.filter (fun x => d x ≤ c x) := by
    intro a ha
    rcases le_total (c a) (d a) with l | l
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, l⟩)
  have aux := (card_le_card h).trans (card_union_le _ _)
  omega

/-- If the first edge is not fixed at the cut, both entries coincide. -/
theorem outside {V : Type*} [LinearOrder V] (d c z : V) (dc : d < c)
    (old : V → Bool) (fresh : Bool)
    (h : (if d ≤ z then old d else fresh) ≠ old d) :
    (if c ≤ z then old c else fresh) ≠ old d := by
  have lt : z < d := by
    by_contra! bad
    exact h (if_pos bad)
  rw [if_neg (not_le.mpr lt)] at h
  rw [if_neg (not_le.mpr (lt.trans dc))]
  exact h

/-- Exchanging the two next symbols when the first side has a lead. -/
theorem balance (a b : ℝ) (h : a < b) :
    a + b / 2 < b + a / 2 := by linarith

#print axioms adjacent
#print axioms cut_convex
#print axioms degree_flip
#print axioms majority
#print axioms outside
#print axioms balance
end Erdos564MatrixTurn
