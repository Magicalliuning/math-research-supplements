import Marks11
import Corners11p120q60at10d15
namespace DelacorteRadialBound.Eleven
open Two
abbrev Grid := Label 11 ≃ Cell 11

theorem opposite (q : Grid) (high : 1101631 < siteScore q) :
    ∃ h : Equiv.Perm (Cell 11), GridR1.PreservesDistance h ∧
      siteScore (q.trans h) = siteScore q ∧ h (q 119) = (0,0) ∧ h (q 59) = (10,10) := by
  have corners := Pack.Marks11.force q high
  obtain ⟨h,iso,x,y⟩ := Two.normalize (q 119) (q 59)
    (q.injective.ne (by decide)) (corners _ (by decide)) (corners _ (by decide))
  have e : siteScore (q.trans h) = siteScore q :=
    move_exact (by decide) (Equiv.refl _) h (fun _ _ _ => rfl) iso q
  rcases y with y|y
  · have := Pack.Corners11p120q60at10d15.cap (q.trans h) x y
    omega
  exact ⟨h,iso,e,x,y⟩

theorem precise :
    OMA.S_oeis_a261177.a 11 ≤ 1101739 ↔
      ∀ q : Grid, q 119 = (0,0) → q 59 = (10,10) → siteScore q ≤ 1101739 := by
  have r := Two.bound (n:=11) (by decide) 119 59 (by decide) 1101739
    (fun q high => ⟨Pack.Marks11.force q (by omega) _ (by decide),
                     Pack.Marks11.force q (by omega) _ (by decide)⟩)
  rw [r]
  constructor
  · exact fun h q a b => h q a (.inr b)
  rintro h q a (b|b)
  · exact (Pack.Corners11p120q60at10d15.cap q a b).trans (by decide)
  exact h q a b

end DelacorteRadialBound.Eleven
#print axioms DelacorteRadialBound.Eleven.opposite
#print axioms DelacorteRadialBound.Eleven.precise
