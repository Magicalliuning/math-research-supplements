import BlockPairs
import TenTie

/- Order 10. The seed is the original R1 lower-bound grid. -/
namespace Orbits10
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section
abbrev record : Board 10 := TenTie.contest
abbrev b1 : Board 10 := TenTie.other
theorem value : siteScore record = 593378 := TenTie.two_orbits.1
theorem val1 : siteScore b1 = 593378 := TenTie.two_orbits.2.1

private theorem rigid17 : Rigid (16 : Label 10) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 10, 17 ∣ Paired.num j → ¬ 34 ∣ Paired.num j → ¬ 5 ∣ Paired.num j → ¬ 3 ∣ Paired.num j → j = 16)
    j ((h 17 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 34 ∣ Paired.num (16 : Label 10)) ((h 34 (by decide) (by decide)).mpr e))
    (fun e => (by decide : ¬ 5 ∣ Paired.num (16 : Label 10)) ((h 5 (by decide) (by decide)).mpr e))
    (fun e => (by decide : ¬ 3 ∣ Paired.num (16 : Label 10)) ((h 3 (by decide) (by decide)).mpr e))

private theorem rigid60 : Rigid (59 : Label 10) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 10, 30 ∣ Paired.num j → 20 ∣ Paired.num j → j = 59)
    j ((h 30 (by decide) (by decide)).mp (by decide))
    ((h 20 (by decide) (by decide)).mp (by decide))

def family : Fin 2 → Board 10 := ![record,b1]
private def u : Fin 1 → Label 10 := ![16]
private def v : Fin 1 → Label 10 := ![59]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 10) family u v
  · intro j; fin_cases j
    · exact rigid17
  · intro j; fin_cases j
    · exact rigid60
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 593378 := by
  intro i; fin_cases i
  · exact value
  · exact val1

end
end Orbits10
#check Orbits10.attain
#print axioms Orbits10.different
#print axioms Orbits10.attain
