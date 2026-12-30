import Transfer
import NearAll1
import NearAll9

namespace DelacorteRadialBound.Nine
open Finset

/-- A single chain calculation works with just the three prescribed cells.
    None of the other 78 labels is restricted. -/
theorem west_strict (q : Layout) (a : q 59 = (0,0)) (b : q 71 = (0,8))
    (p : nearWest q) : siteScore q ≤ 298817 := by
  rcases p with t|t
  · exact (Pack.NearAll1.cap q a b t).trans (by decide)
  exact Pack.NearAll9.cap q a b t

theorem threshold_normal (q : Layout) (nf : normal q) (h : 298864 ≤ siteScore q) :
    allCorner q := by
  obtain ⟨a,⟨b,c⟩|k⟩ := filter_frame q nf h
  · simp only [shortNear,mem_insert,mem_singleton] at c
    rcases c with t|t|t|t|t
    · have := west_strict q a b (.inl t); omega
    · have := east_edge q a b (.inl t); omega
    · have := west_strict q a b (.inr t); omega
    · have := east_edge q a b (.inr t); omega
    exact ⟨a,.inl ⟨b,t⟩⟩
  exact ⟨a,.inr k⟩

theorem threshold_representative (q : Layout) (high : 298864 ≤ siteScore q) :
    ∃ h : Equiv.Perm (Cell 9), GridR1.PreservesDistance h ∧
      siteScore (q.trans h) = siteScore q ∧ allCorner (q.trans h) := by
  obtain ⟨h,ih,nf⟩ := normal_isometry q high
  have eq := kept h ih q
  exact ⟨h,ih,eq,threshold_normal _ nf (eq.symm ▸ high)⟩

/-- This includes equality with the lower-bound grid and applies to the
    actual positions on the original board. -/
theorem tie_corners (q : Layout) (high : 298864 ≤ siteScore q) :
    corner (q 59) ∧ corner (q 71) ∧ corner (q 79) := by
  obtain ⟨h,ih,_,_,cases⟩ := threshold_representative q high
  have init := location9 q high
  refine ⟨init.1,init.2.1,corner_back ih _ ?_⟩
  change corner ((q.trans h) 79)
  rcases cases with ⟨_,e|e⟩|⟨_,e⟩ <;> rw [e] <;> unfold corner <;> decide

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.tie_corners
#print axioms DelacorteRadialBound.Nine.west_strict
#print axioms DelacorteRadialBound.Nine.threshold_representative
#print axioms DelacorteRadialBound.Nine.tie_corners
