import ThreeCorners
import DelacorteBridge9_R2
import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1

namespace DelacorteRadialBound.Nine
open Finset
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1

/-- The full side adjacent to the 60 marker is covered, so none of
    the four orderings in the first subproblem need be assumed. -/
theorem first_room : H1 := by
  intro q a b c
  exact fun _ _ => near_bound q a b (.inl c)

def diagonal (q : Layout) :=
  q 59 = (0,0) ∧ q 71 = (8,8) ∧ q 79 = (0,8) ∧
  (q 35 = (0,1) ∨ q 35 = (1,0)) ∧
  (q 29 = (7,8) ∨ q 29 = (8,7)) ∧
  (q 39 = (7,0) ∨ q 39 = (8,0) ∨ q 39 = (8,1)) ∧
  (q 47 = (7,0) ∨ q 47 = (8,0) ∨ q 47 = (8,1)) ∧ q 39 ≠ q 47

/-- Only the two all-corner tasks in the adjacent case and the 24
    diagonal placements are left by this equivalence. -/
theorem remaining_three :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
      H2 ∧ H3 ∧ (∀ q : Layout, diagonal q → siteScore q ≤ 298864) := by
  rw [three]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro q a b c
      exact fun _ _ _ => h q ⟨a,.inl ⟨b,.inl c⟩⟩
    · intro q a b c
      exact fun _ => h q ⟨a,.inl ⟨b,.inr c⟩⟩
    rintro q ⟨a,b,c,_⟩
    exact h q ⟨a,.inr ⟨b,c⟩⟩
  rintro ⟨left,right,diag⟩ q ⟨a,⟨b,c⟩|⟨b,c⟩⟩
  · have f := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1.main
      first_room left right
    apply f q a b
    simpa only [mem_insert,mem_singleton] using (show q 79 = (0,1) ∨
      q 79 = (8,0) ∨ q 79 = (8,8) from .inr c)
  exact DelacorteBridge9.H4R2_to_24core q a b c
    (fun d e f g h => diag q ⟨a,b,c,d,e,f,g,h⟩)

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.first_room
#check DelacorteRadialBound.Nine.remaining_three
#print axioms DelacorteRadialBound.Nine.first_room
#print axioms DelacorteRadialBound.Nine.remaining_three
