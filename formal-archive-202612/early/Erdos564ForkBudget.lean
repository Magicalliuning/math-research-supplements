import Mathlib.Tactic

namespace Erdos564ForkBudget

/-- Number of colours available when k further clique halvings are possible. -/
def palette (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d+1, k+1 => palette q d (k+1) + q * palette q d k

theorem palette_succ (q d k : ℕ) :
    palette q (d+1) (k+1) = palette q d (k+1) + q * palette q d k := rfl

/-- The ordered family of bounded-size index sets, with q possible tags per index. -/
def count (q d k : ℕ) : ℕ := ∑ i ∈ Finset.range (k+1), d.choose i * q^i

theorem count_succ (q d k : ℕ) : count q (d+1) (k+1) = count q d (k+1) + q * count q d k := by
  induction k with
  | zero =>
    simp [count, Finset.sum_range_succ]
    ring
  | succ k ih =>
    have split (a b : ℕ) : count q a (b+1) = count q a b + a.choose (b+1) * q^(b+1) := by
      simp only [count, Finset.sum_range_succ]
    rw [split (d+1) (k+1), ih, split d (k+1), split d k,
      Nat.choose_succ_succ]
    ring

theorem palette_count (q d k : ℕ) : palette q d k = count q d k := by
  induction d generalizing k with
  | zero =>
    induction k with
    | zero => simp [palette, count]
    | succ k ih =>
      rw [show count q 0 (k+1) = count q 0 k + (0:ℕ).choose (k+1) * q^(k+1) by
        simp only [count, Finset.sum_range_succ]]
      simpa [palette, Nat.choose_eq_zero_of_lt] using ih
  | succ d ih =>
    cases k with
    | zero => simp [palette, count]
    | succ k => rw [palette_succ,count_succ,ih,ih]

/-- Disjoint groups cannot charge the same changed triple twice. -/
theorem distinct_marks {A B : Type*} [DecidableEq A] [DecidableEq B]
    (families : Finset A) (marks : Finset B) (pick : A → B)
    (mem : ∀ i ∈ families, pick i ∈ marks)
    (inj : Set.InjOn pick (families : Set A)) : families.card ≤ marks.card := by
  calc
    families.card = (families.image pick).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ marks.card := Finset.card_le_card (by intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact mem i hi)

#print axioms palette_count
#print axioms distinct_marks
end Erdos564ForkBudget
