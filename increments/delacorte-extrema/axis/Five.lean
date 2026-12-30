import Seven
import Sub9t7k0
import Sub9t7k80
import Sub9t17k0
import Sub9t17k79
import Sub9t17k80

namespace DelacorteRadialBound.Nine
open Finset
theorem east_edge (q : Layout) (a : q 59 = (0,0)) (b : q 71 = (0,8))
    (c : q 79 = (0,7) ∨ q 79 = (1,8)) : siteScore q ≤ 298862 := by
  rcases c with g|g
  · by_cases k : q 47 = (8,8)
    · exact (Pack.Sub9t7k80.cap q a b g k).trans (by decide)
    have ex : ∀ s : Cell 9, s ≠ (8,8) →
        ([80] : List ℕ).contains (Pack.Sub9t7k0.ix s) = false := by decide +kernel
    exact Pack.Sub9t7k0.cap q a b g (ex _ k)
  · by_cases k : q 47 = (8,8)
    · exact (Pack.Sub9t17k80.cap q a b g k).trans (by decide)
    by_cases l : q 47 = (8,7)
    · exact (Pack.Sub9t17k79.cap q a b g l).trans (by decide)
    have ex : ∀ s : Cell 9, s ≠ (8,8) → s ≠ (8,7) →
        ([80,79] : List ℕ).contains (Pack.Sub9t17k0.ix s) = false := by decide +kernel
    exact (Pack.Sub9t17k0.cap q a b g (ex _ k l)).trans (by decide)

def western : Finset (Cell 9) := {(0,1),(1,0),(8,0),(8,8)}
def remaining (q : Layout) :=
  q 59 = (0,0) ∧ ((q 71 = (0,8) ∧ q 79 ∈ western) ∨ (q 71 = (8,8) ∧ q 79 = (0,8)))

theorem five : OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, remaining q → siteScore q ≤ 298864 := by
  rw [seven]
  constructor
  · intro h q u
    obtain ⟨a,(⟨b,c⟩|k)⟩ := u
    · have s : western ⊆ shortNear := by decide +kernel
      exact h q ⟨a,.inl ⟨b,s c⟩⟩
    exact h q ⟨a,.inr k⟩
  · intro h q u
    obtain ⟨a,(⟨b,c⟩|k)⟩ := u
    · have s : ∀ i, i ∈ shortNear → i ∈ western ∨ i = (0,7) ∨ i = (1,8) := by decide +kernel
      rcases s _ c with v|v
      · exact h q ⟨a,.inl ⟨b,v⟩⟩
      exact (east_edge q a b v).trans (by decide)
    exact h q ⟨a,.inr k⟩
end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.five
#print axioms DelacorteRadialBound.Nine.east_edge
#print axioms DelacorteRadialBound.Nine.five
