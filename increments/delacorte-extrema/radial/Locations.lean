import Off60
import Off72
import Inner80
namespace DelacorteRadialBound
def corner (s : Cell 9) : Prop :=
  (s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 0 ∨ s.2 = 8)
def rim (s : Cell 9) : Prop := corner s ∨
  ((s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 1 ∨ s.2 = 7)) ∨
  ((s.2 = 0 ∨ s.2 = 8) ∧ (s.1 = 1 ∨ s.1 = 7))

theorem location9 (q : Label 9 ≃ Cell 9) (score : 298864 ≤ siteScore q) :
    corner (q 59) ∧ corner (q 71) ∧ rim (q 79) := by
  have a : ∀ s : Cell 9, 128 ≤ radius 9 s → corner s := by unfold corner; decide +kernel
  have b : ∀ s : Cell 9, 100 ≤ radius 9 s → rim s := by unfold rim corner; decide +kernel
  refine ⟨a _ (le_of_not_gt ?_),a _ (le_of_not_gt ?_),b _ (le_of_not_gt ?_)⟩
  · intro t; have := Off60.cap q t; omega
  · intro t; have := Off72.cap q t; omega
  · intro t; have := Inner80.cap q t; omega
end DelacorteRadialBound
#check DelacorteRadialBound.location9
#print axioms DelacorteRadialBound.location9
