import West
import Close_H1
import Close_H2
/- Liuning Peng, with AI assistance. The two terminal families use the
   previously released two-stage proof tables. The parent here is the
   original score bound for order nine. -/
namespace DelacorteRadialBound.Nine
open Finset

def allCorner (q : Layout) : Prop :=
  q 59 = (0,0) ∧ ((q 71 = (0,8) ∧ (q 79 = (8,0) ∨ q 79 = (8,8))) ∨
    (q 71 = (8,8) ∧ q 79 = (0,8)))

theorem near_bound (q : Layout) (a : q 59 = (0,0)) (b : q 71 = (0,8))
    (p : nearWest q) : siteScore q ≤ 298864 := by
  by_contra! gt
  obtain ⟨h,k,v⟩ := west q a b p gt.le
  rcases p with t|t
  · exact gt.not_ge (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H1_R1_H1.proved
      q a b t h k v)
  exact gt.not_ge (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1_H1.proved
    q a b t h k v)

/-- All three choices refer to ordered landmarks, not an unordered triple. -/
theorem three :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, allCorner q → siteScore q ≤ 298864 := by
  rw [smaller]
  constructor
  · rintro h q ⟨a,w⟩
    exact h q ⟨a,.inr w⟩
  rintro h q ⟨a,⟨b,c,_⟩|w⟩
  · exact near_bound q a b c
  exact h q ⟨a,w⟩

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.three
#print axioms DelacorteRadialBound.Nine.near_bound
#print axioms DelacorteRadialBound.Nine.three
