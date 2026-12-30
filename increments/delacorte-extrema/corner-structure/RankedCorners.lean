import PrimeOrder
import ThreeCorners

namespace DelacorteRadialBound.Nine
open PrimeExchange

/-- Comparing two different primes at the same quotient can never
    relabel a product of 2, 3, and 5 on this grid. -/
theorem outside_marks (i j : Label 9) (h : Peers 81 (i.val+1) (j.val+1)) :
    ∀ k : Label 9, k ∈ ({59,71,79,35,29,39,47,23,19} : Finset (Label 9)) →
      h.exchange k = k := by
  have tab : ∀ p : Label 9, Nat.Prime (p.val+1) → 81/(p.val+1) < p.val+1 →
      ∀ k : Label 9, k ∈ ({59,71,79,35,29,39,47,23,19} : Finset (Label 9)) →
      ¬p.val+1 ∣ k.val+1 := by decide +kernel
  intro k hk
  have right : 81/(j.val+1) < j.val+1 := h.count ▸ (h.small.trans h.lt)
  exact h.fixed k (tab i h.left h.small k hk) (tab j h.right right k hk)

theorem closed_corner : PrimeExchange.Closed allCorner := by
  intro b ok i j _ h
  have keep := outside_marks i j h
  have x := keep 59 (by decide)
  have y := keep 71 (by decide)
  have z := keep 79 (by decide)
  simpa only [allCorner,Peers.move,Equiv.trans_apply,x,y,z] using ok

theorem ranked_corners :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, allCorner q → Ranked q → siteScore q ≤ 298864 :=
  three.trans (restricted_iff _ closed_corner _)

theorem nine_family_values (b : Layout) (r : Ranked b) :
    block 17 b ≤ block 19 b ∧ block 29 b ≤ block 31 b ∧ block 31 b ≤ block 37 b := by
  have le (i j : Label 9) (lt : i < j) (p : Peers 81 (i.val+1) (j.val+1)) :
      block (i.val+1) b ≤ block (j.val+1) b := by
    rcases r i j lt p with u|u
    · exact u.le
    exact u.1.le
  exact ⟨le 16 18 (by decide) ⟨by decide,by decide,by decide,by decide⟩,
    le 28 30 (by decide) ⟨by decide,by decide,by decide,by decide⟩,
    le 30 36 (by decide) ⟨by decide,by decide,by decide,by decide⟩⟩

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.ranked_corners
#print axioms DelacorteRadialBound.Nine.closed_corner
#print axioms DelacorteRadialBound.Nine.ranked_corners
#print axioms DelacorteRadialBound.Nine.nine_family_values
