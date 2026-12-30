import Mathlib.Tactic
namespace Erdos564Records

/-- A union of coded images recovers the query location from membership tests.
Only injectivity within the selected transversal is needed. -/
theorem decode {I J V : Type*} (S : J → Set I)
    (sep : ∀ x y, (∀ j, x ∈ S j ↔ y ∈ S j) → x = y)
    (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (same : ∀ j, f '' S j = g '' S j)
    {x y : I} (e : f x = g y) : x = y := by
  apply sep
  intro j
  have h : f x ∈ f '' S j ↔ g y ∈ g '' S j := by rw [same j, e]
  constructor
  · intro hx
    obtain ⟨v,hv,he⟩ := h.mp (Set.mem_image_of_mem f hx)
    exact hg he ▸ hv
  · intro hy
    obtain ⟨v,hv,he⟩ := h.mpr (Set.mem_image_of_mem g hy)
    exact hf he ▸ hv

theorem restore {I J V : Type*} (S : J → Set I)
    (sep : ∀ x y, (∀ j, x ∈ S j ↔ y ∈ S j) → x = y)
    (cover : ∀ x, ∃ j, x ∈ S j)
    (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (same : ∀ j, f '' S j = g '' S j) : f = g := by
  funext x
  obtain ⟨j,hj⟩ := cover x
  have h : f x ∈ g '' S j := (same j) ▸ Set.mem_image_of_mem f hj
  obtain ⟨y,_,hy⟩ := h
  have : x = y := decode S sep f g hf hg same hy.symm
  exact this.symm ▸ hy.symm

theorem holes {V : Type*} [DecidableEq V] (K A : Finset V) (r d : ℕ)
    (h : K.card ≤ r) (l : r ≤ (K ∩ A).card + d) : (K \ A).card ≤ d := by
  have e := Finset.card_sdiff_add_card_inter K A
  omega

/-- From the sum of negative log probabilities choose one inexpensive record. -/
theorem choose_slice {I : Type*} [Fintype I] [Nonempty I]
    (cost : I → ℝ) (b : ℝ)
    (h : ∑ i, cost i ≤ (Fintype.card I : ℝ) * b) : ∃ i, cost i ≤ b := by
  by_contra! e
  have bad := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := I))
    (fun i _ => e i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bad
  exact (not_lt.mpr h) bad

/-- Deleting entire columns that collided with earlier positions. -/
theorem keep_half (h lost repeats : ℕ) (a : lost ≤ repeats) (b : repeats < h/2) :
    h ≤ 2*(h-lost) := by omega

theorem forbid (J S : Finset ℕ) (a : 3 ≤ J.card) (b : (J ∩ S).card ≤ 1) :
    2 ≤ (J \ S).card := by
  have e := Finset.card_sdiff_add_card_inter J S
  omega

/-- In a second sampling, distinct codes alone ensure query separation. -/
theorem separate {U V W : Type*} (q : U → V) (code : V → W) (a : U → W)
    (h : ∀ u, code (q u) = a u) {x y} (ne : a x ≠ a y) : q x ≠ q y := by
  intro e
  exact ne ((h x).symm.trans (by rw [e, h y]))

#print axioms decode
#print axioms restore
#print axioms holes
#print axioms choose_slice
#print axioms keep_half
#print axioms forbid
#print axioms separate
end Erdos564Records
