import PrefixRankInvariant
import PrefixesSixK1Entries

/-! Four of the five sections use the same entries at every
projection rank. The unrestricted natural number k is intentional. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Qutrit.PrefixShared
open Qutrit.BernsteinCore Qutrit.PrefixesPoly Qutrit.PrefixRankInvariant

theorem section0 (k : Nat) :
    Qutrit.PrefixesSixK1.entries_s0 = prefixSectionEntriesPure k 10 3 16200 0 := by
  exact Eq.trans (show Qutrit.PrefixesSixK1.entries_s0 = prefixSectionEntriesPure 1 10 3 16200 0 from Eq.refl _)
    (section_irrel 1 k 10 3 16200 0 (by decide))

#print axioms section0
end Qutrit.PrefixShared
