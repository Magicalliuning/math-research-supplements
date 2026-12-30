import Mathlib.Tactic

namespace Erdos564Switching
open Finset
variable {V W : Type*}

/-- The first request costs nothing. A change subsequently costs one unit. -/
def cost [DecidableEq W] (old : Option W) (p : W) : ℕ :=
  if old = none ∨ old = some p then 0 else 1

def tour (U : Finset V) (R : V → V → Prop) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (R x y ↔ ¬ R y x)

def Play [DecidableEq W] (F : V → V → W) (b B : ℕ) :
    ℕ → ℕ → Option W → Finset V → Prop
  | 0, _, _, U => B < U.card
  | n+1, s, old, U =>
      ∀ p, cost old p ≤ s →
      ∀ R, tour U R →
      ∀ D : Finset V, D.card ≤ B →
      ∃ x ∈ U, x ∉ D ∧ ∀ g : V → Fin b,
        ∃ i : Fin b, ∃ T : Finset V,
          (∀ y, y ∈ T ↔ y ∈ U ∧ x ≠ y ∧ R x y ∧ F x y = p ∧ g y = i) ∧
          Play F b B n (s - cost old p) (some p) T

/-- A losing state fixes its challenge before it sees a legal first point.
The partition can depend on the point. -/
theorem challenge [DecidableEq W] {F : V → V → W} {b B n s : ℕ}
    {U : Finset V} {old : Option W} (h : ¬ Play F b B (n+1) s old U) :
    ∃ p, cost old p ≤ s ∧ ∃ R, tour U R ∧ ∃ D : Finset V, D.card ≤ B ∧
      ∀ x ∈ U, x ∉ D → ∃ g : V → Fin b, ∀ i : Fin b, ∀ T : Finset V,
        (∀ y, y ∈ T ↔ y ∈ U ∧ x ≠ y ∧ R x y ∧ F x y = p ∧ g y = i) →
        ¬ Play F b B n (s - cost old p) (some p) T := by
  rw [Play] at h
  push Not at h
  exact h

theorem keep_inside {F : V → V → W} {R : V → V → Prop} {p : W}
    {b : ℕ} {g : V → Fin b} {x : V} {U T S : Finset V} {i : Fin b}
    (defT : ∀ y, y ∈ T ↔ y ∈ U ∧ x ≠ y ∧ R x y ∧ F x y = p ∧ g y = i)
    (out : ∀ y ∈ S, y ∈ U ∧ x ≠ y ∧ R x y ∧ F x y = p) :
    S.filter (fun y => g y = i) ⊆ T := by
  intro y hy
  obtain ⟨ys, gy⟩ := mem_filter.mp hy
  obtain ⟨yu, ne, r, col⟩ := out y ys
  exact (defT y).mpr ⟨yu, ne, r, col, gy⟩

/-- If all segments are missed, every successful word list on a segment
must use up one change on it. Distinct segments have separate budgets. -/
theorem hit {I J K : Type*} (A : Finset I) (segments : Finset J)
    (slots : J → Finset K) (word request : I → K → W) (s : ℕ)
    (many : 2*s < segments.card) (nonemptyA : 0 < A.card)
    (full : J → Finset I)
    (subset : ∀ j ∈ segments, full j ⊆ A)
    (major : ∀ j ∈ segments, A.card < 2*(full j).card)
    (allwords : ∀ j ∈ segments, ∀ i ∈ full j, ∀ p, ∃ k ∈ slots j, word i k = p)
    (budget : ∀ i ∈ A, ∀ S : Finset J, S ⊆ segments →
      (∀ j ∈ S, ¬ ∃ p, ∀ k ∈ slots j, request i k = p) → S.card ≤ s) :
    ∃ j ∈ segments, ∃ i ∈ A, ∃ k ∈ slots j, word i k = request i k := by
  classical
  by_contra! miss
  have single : ∀ i ∈ A, (segments.filter (fun j => i ∈ full j)).card ≤ s := by
    intro i hi
    apply budget i hi _ (filter_subset _ _)
    intro j hj hconst
    obtain ⟨js, ij⟩ := mem_filter.mp hj
    obtain ⟨p, hp⟩ := hconst
    obtain ⟨k, hk, hw⟩ := allwords j js i ij p
    exact miss j js i hi k hk (hw.trans (hp k hk).symm)
  have upper : ∑ j ∈ segments, (full j).card ≤ A.card*s := by
    calc
      _ = ∑ j ∈ segments, ∑ i ∈ A, if i ∈ full j then 1 else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have eq : A.filter (fun i => i ∈ full j) = full j := by
          ext i
          exact mem_filter.trans (and_iff_right_of_imp fun h => subset j hj h)
        rw [eq]
      _ = ∑ i ∈ A, ∑ j ∈ segments, if i ∈ full j then 1 else 0 := sum_comm
      _ ≤ ∑ _i ∈ A, s := by
        apply sum_le_sum
        intro i hi
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact single i hi
      _ = _ := by simp
  have lower : segments.card * A.card ≤ 2 * ∑ j ∈ segments, (full j).card := by
    rw [mul_sum]
    simpa using sum_le_sum (s := segments)
      (f := fun _ => A.card) (g := fun j => 2 * (full j).card)
      (fun j hj => (major j hj).le)
  have contra := Nat.mul_lt_mul_of_pos_right many nonemptyA
  nlinarith

#print axioms challenge
#print axioms keep_inside
#print axioms hit
end Erdos564Switching
