import Mathlib.Tactic

namespace Erdos564LabelCore
open Finset

/-- Same round, same missing colour and word. Use the first actual
deletion, not the equality of rounds alone. -/
theorem earliest {t₀ t₁ t₂ : ℕ} {c f : Bool}
    (e₀ : t₀ ≤ t₁ → t₀ ≤ t₂ → f ≠ c)
    (e₁ : t₁ ≤ t₀ → t₁ ≤ t₂ → f ≠ c)
    (e₂ : t₂ ≤ t₀ → t₂ ≤ t₁ → f ≠ c) : f = !c := by
  have h : f ≠ c := by
    rcases le_total t₀ t₁ with h|h
    · rcases le_total t₀ t₂ with g|g
      · exact e₀ h g
      · exact e₂ g (g.trans h)
    · rcases le_total t₁ t₂ with g|g
      · exact e₁ h g
      · exact e₂ (g.trans h) g
  cases f <;> cases c <;> simp_all

/-- A long block contains enough vertices that were never assigned a
same-word failure at any round. -/
theorem retain {V I : Type*} (block kept : Finset V) (types : Finset I)
    (bad : I → Finset V) (k D : ℕ)
    (size : 2*(k-1)*(D+1)+D+2 ≤ block.card)
    (ntype : types.card = 2*(D+1))
    (small : ∀ i ∈ types, (bad i).card ≤ k-1)
    (cover : ∀ x ∈ block, x ∉ kept → ∃ i ∈ types, x ∈ bad i) :
    D+2 ≤ kept.card := by
  classical
  have sub : block ⊆ kept ∪ types.biUnion bad := by
    intro x h
    by_cases g : x ∈ kept
    · exact mem_union_left _ g
    · exact mem_union_right _ (mem_biUnion.mpr (cover x h g))
  have b : (types.biUnion bad).card ≤ 2*(k-1)*(D+1) := by
    apply (card_biUnion_le).trans
    apply (sum_le_sum small).trans
    rw [sum_const, smul_eq_mul, ntype]
    exact le_of_eq (by ring)
  have u := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- A diagonal request uses the preceding period. An oriented split uses
the next one. The earlier endpoint keeps its edge type on the latter. -/
theorem insert_word {V P : Type*} [LinearOrder V] (χ : V → P)
    (rank : V → ℕ) (j : ℕ) (a x b z : V) (p r : P) (cx : χ x = r)
    (ax : a < x) (xb : x < b) (bz : b < z)
    (ca : χ a = p) (cb : χ b = p)
    (ra : j < rank a) (rx : j < rank x) (rb : j < rank b)
    (diagonal : Bool) :
    ∃ w, w < z ∧ j < rank w ∧ χ w = p ∧
       (if diagonal then w < x ∧ j < rank w ∧ χ w = p
        else x < w ∧ j < rank x ∧ χ x = r) := by
  cases diagonal
  · exact ⟨b,bz,rb,cb,xb,rx,cx⟩
  · exact ⟨a,ax.trans (xb.trans bz),ra,ca,ax,ra,ca⟩

/-- Induction over distance from the two ends of the sequence of periods.
Every finite positive rank forces a strictly smaller one next door. -/
theorem central {V : Type*} (D : ℕ) (pos rank : V → ℕ)
    (start : ∀ x, 1 ≤ rank x)
    (drop : ∀ x, 0 < pos x → pos x < 2*D → rank x ≤ D →
      ∃ y, pos y ≤ pos x + 1 ∧ pos x ≤ pos y + 1 ∧ rank y < rank x)
    (x : V) (mid : pos x = D) : D < rank x := by
  suffices h : ∀ j ≤ D, ∀ z, j ≤ pos z → pos z + j ≤ 2*D → j < rank z by
    exact h D le_rfl x mid.ge (by omega)
  intro j
  induction j with
  | zero => intro _ z _ _; exact start z
  | succ j ih =>
    intro hj z hz h'z
    by_contra! bad
    obtain ⟨y,hy,h'y,lt⟩ := drop z (by omega) (by omega) (by omega)
    have := ih (by omega) y (by omega) (by omega)
    omega

#print axioms earliest
#print axioms retain
#print axioms insert_word
#print axioms central
end Erdos564LabelCore
