import Mathlib.Tactic

/- Arithmetic of the two trades. m counts distinct marks, f the free
marks, x their distinct old owners, c the double owners, d the net loss.
a and b are the two sides of the remaining conflict graph. -/
namespace BookTrade

theorem two_books (t m f x c d a b : ℤ)
    (marks : m = x + c + f) (dbl : c ≤ x) (few : f ≤ 1)
    (budget : 2*t+3 ≤ m+1+2*(t-d))
    (change : b-a = x-d) :
    b-a ≥ 1+(m+1)/2-f-c ∧ b-a ≥ 1 ∧ 2*d ≤ m-2 := by omega

theorem anchors (k m x c d a b : ℤ)
    (marks : m = x + c) (dbl : c ≤ x)
    (budget : 2*k+1 ≤ m+6+2*(k-2-d))
    (change : b-a = x-d) :
    b-a ≥ m/2-c ∧ 2*d ≤ m+1 ∧ b ≥ a := by omega

theorem strict_growth (n r p u v : ℤ) (positive : 0 < u)
    (maxSize : n-v+u ≤ n) (overlap : n-v+u = n → r+u ≤ r)
    (common : p = n-v) : u < v ∧ p+u < n := by omega

/-- In any injection of the new side into the old side, the number
not going to old retained vertices is at least the surplus. -/
theorem inject_count {V : Type} [DecidableEq V] (B A : Finset V)
    (m : V → V) (inj : Set.InjOn m (↑B : Set V)) :
    B.card ≤ A.card + (B.image m \ A).card := by
  have size : (B.image m).card = B.card := Finset.card_image_iff.mpr inj
  have sub : B.image m ⊆ A ∪ (B.image m \ A) := by
    intro y hy
    by_cases h : y ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  exact size ▸ ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))

#print axioms two_books
#print axioms anchors
#print axioms strict_growth
#print axioms inject_count
end BookTrade
