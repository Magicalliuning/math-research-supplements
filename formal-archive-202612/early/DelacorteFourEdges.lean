import Mathlib

/-! Finite final cases of the four-by-four Delacorte upper-bound argument.
Coordinates have been doubled and centered; label 4 occupies edge 0.
The full reduction to these cases is in the accompanying mathematical note. -/
namespace DelacorteFourEdges

abbrev Edge := Fin 8

def v : Edge → ℤ × ℤ := ![(-3,-1), (-3,1), (-1,-3), (-1,3), (1,-3), (1,3), (3,-1), (3,1)]

def norm2 (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2

private def possiblePair (a b : Edge) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a < b ∧ norm2 (v a + v b + v 0) = 2

private instance (a b : Edge) : Decidable (possiblePair a b) := by unfold possiblePair; infer_instance

theorem three_pairs : ∀ a b : Edge, possiblePair a b ↔
    (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) := by decide +kernel

/- In a putative score above 1392, labels 5 and 10 have a possible pair, their
sum with label 15 must have norm squared two, and the remaining two cells for
7 and 14 must be opposite. No allocation satisfies all three requirements. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem no_completion : ∀ a b : Edge, possiblePair a b → ∀ t : Edge,
    t ≠ 0 → t ≠ a → t ≠ b → norm2 (v a + v b + v t) = 2 →
    ∀ c e : Edge, c ≠ 0 → e ≠ 0 → c ≠ a → e ≠ a → c ≠ b → e ≠ b →
      c ≠ t → e ≠ t → c ≠ e → v c + v e ≠ 0 := by decide +kernel

/-- At least one of the divisor-4, divisor-6 and divisor-8 groups is unbalanced. -/
theorem conflicting_groups (v4 v6 v8 v12 v16 : ℤ × ℤ) (h : v4 ≠ v6) :
    ¬ (v8 + v16 = 0 ∧ v4 + v8 + v12 + v16 = 0 ∧ v6 + v12 = 0) := by
  rintro ⟨h8, h4, h6⟩
  have h412 : v4 + v12 = 0 := calc
    v4 + v12 = (v4 + v8 + v12 + v16) - (v8 + v16) := by abel
    _ = 0 := by simp [h4, h8]
  exact h (add_right_cancel (h412.trans h6.symm))

#print axioms conflicting_groups
#print axioms three_pairs
#print axioms no_completion
end DelacorteFourEdges

