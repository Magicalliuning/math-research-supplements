import Mathlib.Tactic

/- Auxiliary finite statements for the written proof, in a single colour. -/
namespace ConditionalFibres
open Finset

/-- Zone counts for a surviving clique, excluding the reserve. -/
theorem zones (r b o q : ℕ) (total : r + b + o = q)
    (outside : 2 ≤ r → b + o = 0) (bulk : 2 ≤ o → b = 0) :
    r = q ∨ q ≤ o + 1 ∨ q ≤ b + 2 := by
  omega

/-- In the matching plant, the ban on two equal and a different label. -/
theorem matching {ι β : Type*} (s : Finset ι) (f : ι → β)
    (ban : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → ∀ z ∈ s, f z = f x) :
    Set.InjOn f (s : Set ι) ∨ ∀ u ∈ s, ∀ v ∈ s, f u = f v := by
  by_cases h : Set.InjOn f (s : Set ι)
  · exact Or.inl h
  · unfold Set.InjOn at h
    push Not at h
    obtain ⟨x, hx, y, hy, he, hn⟩ := h
    have same := ban x hx y hy hn he
    exact Or.inr (fun u hu v hv => (same u hu).trans (same v hv).symm)

/-- In the opposite plant, the ban on three different labels. -/
theorem opposite {ι β : Type*} (s : Finset ι) (f : ι → β)
    (hs : s.Nonempty)
    (ban : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → ∀ z ∈ s, f z = f x ∨ f z = f y) :
    ∃ a b : β, ∀ z ∈ s, f z = a ∨ f z = b := by
  obtain ⟨x, hx⟩ := hs
  by_cases h : ∀ y ∈ s, f y = f x
  · exact ⟨f x, f x, fun y hy => Or.inl (h y hy)⟩
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  exact ⟨f x, f y, ban x hx y hy (Ne.symm hne)⟩

/-- Unused cells for two ordinary candidates of a transversal must coincide. -/
theorem sameCell {ι β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → β) (h : Set.InjOn f (s : Set ι))
    (size : s.card + 1 = Fintype.card β)
    (a b : β) (ha : a ∉ s.image f) (hb : b ∉ s.image f) :
    a = b := by
  by_contra ne
  have nb : b ∉ insert a (s.image f) := by simp [Ne.symm ne, hb]
  have upper := Finset.card_le_univ (insert b (insert a (s.image f)))
  rw [card_insert_of_notMem nb, card_insert_of_notMem ha, card_image_of_injOn h] at upper
  omega

/-- The leading cubic cost of a two-cell split. -/
theorem splitCost (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y)^3 ≤ 4*(x^3 + y^3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

/-- Conditional failure outside the reserve. A successful draw needs a
reserve point, or a clique outside the planted transversals. -/
theorem charge {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (good : ι → Prop)
    [DecidablePred good] (e : ℝ) (he : 0 ≤ e)
    (hw : ∀ i ∈ s, 0 ≤ w i) (prob : ∀ i ∈ s, u i ≤ 1)
    (rare : ∀ i ∈ s, good i → u i ≤ 2*e) :
    (∑ i ∈ s, w i * u i) ≤
      (∑ i ∈ s, w i) * (2*e) + ∑ i ∈ s, if good i then 0 else w i := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : good i
  · rw [if_pos h, add_zero]
    exact mul_le_mul_of_nonneg_left (rare i hi h) (hw i hi)
  · rw [if_neg h]
    have hwi := hw i hi
    have m := mul_le_mul_of_nonneg_left (prob i hi) hwi
    rw [mul_one] at m
    exact m.trans (le_add_of_nonneg_left (by positivity))

/-- The second moment for a fixed pattern on a random old tuple. -/
theorem collision {ι : Type*} (s : Finset ι) (p : ι → ℝ) (a : ℝ)
    (total : ∑ i ∈ s, p i = 1) (flat : (s.card : ℝ) * a = 1) :
    (∑ i ∈ s, (p i - a)^2) = (∑ i ∈ s, p i ^ 2) - a := by
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, total,
    sum_const, nsmul_eq_mul, pow_two a, ← mul_assoc (s.card : ℝ), flat]
  ring

#print axioms zones
#print axioms matching
#print axioms opposite
#print axioms sameCell
#print axioms splitCost
#print axioms charge
#print axioms collision
end ConditionalFibres
