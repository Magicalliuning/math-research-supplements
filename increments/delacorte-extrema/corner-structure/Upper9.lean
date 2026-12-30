import FrameTransfer
import Adjacent
import RecordSide
import Opposite

namespace DelacorteRadialBound.Nine

theorem original_bound : OMA.S_oeis_a261177.a 9 ≤ 299052 := by
  apply (bound_by_corners (by decide : 298864 ≤ 299052)).mpr
  rintro q ⟨a,⟨b,c|c⟩|⟨b,c⟩⟩
  · exact (Pack.Adjacent.cap q a b c).trans (by decide)
  · exact Pack.RecordSide.cap q a b c
  exact (Pack.Opposite.cap q a b c).trans (by decide)

theorem large_placement (q : Layout) (h : 298986 < siteScore q) :
    ∃ f : Equiv.Perm (Cell 9), GridR1.PreservesDistance f ∧
      siteScore (q.trans f) = siteScore q ∧
      f (q 59) = (0,0) ∧ f (q 71) = (0,8) ∧ f (q 79) = (8,8) := by
  obtain ⟨f,p,e,a,⟨b,c|c⟩|⟨b,c⟩⟩ := corner_representative q (by omega)
  · have := Pack.Adjacent.cap (q.trans f) a b c
    omega
  · exact ⟨f,p,e,a,b,c⟩
  have := Pack.Opposite.cap (q.trans f) a b c
  omega

end DelacorteRadialBound.Nine
#check DelacorteRadialBound.Nine.original_bound
#print axioms DelacorteRadialBound.Nine.original_bound
#print axioms DelacorteRadialBound.Nine.large_placement
