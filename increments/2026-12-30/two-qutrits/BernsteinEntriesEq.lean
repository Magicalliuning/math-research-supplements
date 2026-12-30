import BernsteinCore
import BernsteinPoly
import Norm402Entries
import Norm368Entries

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-! Pure kernel `Eq.refl` verification that all 7 hardcoded sparse entry tables
in `Norm402Entries` and `Norm368Entries` are definitionally equal to the
symbolic polarized quadratic forms `BernsteinPoly.sectionEntriesPoly`. -/

namespace Qutrit.BernsteinEntriesEq
open Qutrit.BernsteinCore
open Qutrit.BernsteinPoly

theorem norm402_s0_eq : Qutrit.Norm402.entries_s0 = sectionEntriesPoly 402 0 := Eq.refl _
theorem norm402_s1_eq : Qutrit.Norm402.entries_s1 = sectionEntriesPoly 402 1 := Eq.refl _
theorem norm402_s2_eq : Qutrit.Norm402.entries_s2 = sectionEntriesPoly 402 2 := Eq.refl _
theorem norm402_s3_eq : Qutrit.Norm402.entries_s3 = sectionEntriesPoly 402 3 := Eq.refl _
theorem norm402_s4_eq : Qutrit.Norm402.entries_s4 = sectionEntriesPoly 402 4 := Eq.refl _
theorem norm402_s5_eq : Qutrit.Norm402.entries_s5 = sectionEntriesPoly 402 5 := Eq.refl _
theorem norm402_s6_eq : Qutrit.Norm402.entries_s6 = sectionEntriesPoly 402 6 := Eq.refl _

theorem norm368_s0_eq : Qutrit.Norm368.entries_s0 = sectionEntriesPoly 368 0 := Eq.refl _
theorem norm368_s1_eq : Qutrit.Norm368.entries_s1 = sectionEntriesPoly 368 1 := Eq.refl _
theorem norm368_s2_eq : Qutrit.Norm368.entries_s2 = sectionEntriesPoly 368 2 := Eq.refl _
theorem norm368_s3_eq : Qutrit.Norm368.entries_s3 = sectionEntriesPoly 368 3 := Eq.refl _
theorem norm368_s4_eq : Qutrit.Norm368.entries_s4 = sectionEntriesPoly 368 4 := Eq.refl _
theorem norm368_s5_eq : Qutrit.Norm368.entries_s5 = sectionEntriesPoly 368 5 := Eq.refl _
theorem norm368_s6_eq : Qutrit.Norm368.entries_s6 = sectionEntriesPoly 368 6 := Eq.refl _

#print axioms norm402_s0_eq
#print axioms norm402_s6_eq
#print axioms norm368_s0_eq
#print axioms norm368_s6_eq

end Qutrit.BernsteinEntriesEq
