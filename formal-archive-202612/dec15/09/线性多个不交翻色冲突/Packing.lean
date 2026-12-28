import Mathlib.Tactic
namespace Erdos564Packing
open Finset

/-- If different surviving errors each have two distinct preimages
before removal, the next error count is at most half. -/
theorem halve {α : Type*} (old next : Finset α) (f : α → α)
    (pre : ∀ e ∈ next, ∃ a ∈ old, ∃ b ∈ old, a ≠ b ∧ f a = e ∧ f b = e) :
    2 * next.card ≤ old.card := by
  classical
  let U := fun e => old.filter (fun a => f a = e)
  have pair : Set.PairwiseDisjoint (next : Set α) U := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a hi hj
    exact hne (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
  have low : ∀ e ∈ next, 2 ≤ (U e).card := by
    intro e he
    obtain ⟨a,ha,b,hb,ne,h₁,h₂⟩ := pre e he
    have s : ({a,b} : Finset α) ⊆ U e := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨ha,h₁⟩
      · exact mem_filter.mpr ⟨hb,h₂⟩
    simpa [ne] using card_le_card s
  have inc : next.biUnion U ⊆ old := by
    exact biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have upper := card_le_card inc
  rw [card_biUnion pair] at upper
  have lower := Finset.sum_le_sum low
  simpa [mul_comm] using lower.trans upper

theorem source_error {α : Type*} (f : α → α) (a e : α)
    (bad : f e ≠ e) (pre : f a = e) : f a ≠ a := by
  intro exactA
  have : a = e := exactA.symm.trans pre
  exact bad (this ▸ pre)

/-- A vertex outside the unique wrong source's target prevents that source. -/
theorem absent {α : Type*} (f : Finset α → Finset α)
    (V T e a : Finset α) (x : α) (sub : T ⊆ V)
    (only : ∀ b ⊆ V, f b = e → b = a)
    (ha : x ∈ a) (hmiss : x ∉ T) : ∀ b ⊆ T, f b ≠ e := by
  intro b hb he
  have eq := only b (Subset.trans hb sub) he
  exact hmiss (hb (eq.symm ▸ ha))

/-- On each set T only exceptions to a covered core may see an absent face. -/
theorem hits {α : Type*} (T K e : Finset α) (f : Finset α → Finset α)
    (he : e ⊆ T)
    (covered : e ⊆ K → ∃ b ⊆ T, f b = e)
    (miss : ∀ b ⊆ T, f b ≠ e) :
    ∃ x ∈ e, x ∈ T ∧ x ∉ K := by
  by_contra! h
  have inc : e ⊆ K := fun x hx => h x hx (he hx)
  obtain ⟨b,hb,hf⟩ := covered inc
  exact miss b hb hf

theorem waste (a B D : ℕ) (pos : 0 < D)
    (cost : a * D ≤ 6 * (B * D)) : a ≤ 6*B := by
  rw [← mul_assoc] at cost
  exact Nat.le_of_mul_le_mul_right cost pos

/-- The second independent sample cannot avoid seeing the same images. -/
theorem intersection {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    (∑ i, p i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, p i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) p
  simpa using h

theorem multiple (a : ℕ) (h : 2 ≤ a) : a ≤ 2*(a-1) := by omega

theorem keep_sign (B used red blue : ℕ) (cost : used ≤ 3*(B+1))
    (many : 4*(B+1) ≤ blue) (enough : red = B+1) :
    B < red ∧ B < blue-used := by omega

#print axioms halve
#print axioms source_error
#print axioms absent
#print axioms hits
#print axioms waste
#print axioms intersection
#print axioms multiple
#print axioms keep_sign
end Erdos564Packing
