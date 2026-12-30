import BlockPairs

/- Order 8. The seed is the original R1 lower-bound grid. -/
namespace Orbits8
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section

private def forward : Array (Fin 64) := #[26,19,45,11,34,60,52,17,22,31,18,5,21,54,14,49,43,2,42,40,59,3,20,48,13,32,9,1,25,0,33,16,41,10,24,56,37,53,50,6,36,8,35,61,57,51,28,7,12,58,46,23,44,55,39,62,4,38,29,63,27,30,15,47]
private def backward : Array (Fin 64) := #[29,27,17,21,56,11,39,47,41,26,33,3,48,24,14,62,31,7,10,1,22,12,8,51,34,28,0,60,46,58,61,9,25,30,4,42,40,36,57,54,19,32,18,16,52,2,50,63,23,15,38,45,6,37,13,53,35,44,49,20,5,43,55,59]
private def direct (i : Fin 64) := forward[i.val]?.getD 0
private def reverse (i : Fin 64) := backward[i.val]?.getD 0
def record : Board 8 :=
  let f : Equiv.Perm (Fin 64) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=8) (n:=8)).symm
theorem value : siteScore record = 137617 := by
  rw [unordered,show GridR1.score record = 137617 from by decide +kernel];rfl
private theorem h29x31 : Peers 64 29 31 :=
  ⟨by decide,by decide,by decide,by decide⟩

def b1 : Board 8 := h29x31.move record
theorem val1 : siteScore b1 = 137617 :=
  (equal_pair h29x31 record 28 57 30 61
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

private theorem rigid29 : Rigid (28 : Label 8) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 8, 29 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 28)
    j ((h 29 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (28 : Label 8)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid60 : Rigid (59 : Label 8) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 8, 30 ∣ Paired.num j → 20 ∣ Paired.num j → j = 59)
    j ((h 30 (by decide) (by decide)).mp (by decide))
    ((h 20 (by decide) (by decide)).mp (by decide))

def family : Fin 2 → Board 8 := ![record,b1]
private def u : Fin 1 → Label 8 := ![28]
private def v : Fin 1 → Label 8 := ![59]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 8) family u v
  · intro j; fin_cases j
    · exact rigid29
  · intro j; fin_cases j
    · exact rigid60
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 137617 := by
  intro i; fin_cases i
  · exact value
  · exact val1

end
end Orbits8
#check Orbits8.attain
#print axioms Orbits8.different
#print axioms Orbits8.attain
