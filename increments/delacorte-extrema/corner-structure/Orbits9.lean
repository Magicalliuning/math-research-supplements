import BlockPairs

/- Order 9. The seed is the original R1 lower-bound grid. -/
namespace Orbits9
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section

private def forward : Array (Fin 81) := #[22,38,47,43,23,52,33,28,46,19,20,75,56,65,36,35,59,26,21,64,44,25,42,54,37,15,4,62,57,73,29,76,70,34,10,0,67,55,2,17,30,1,39,77,6,66,50,7,51,5,14,27,32,63,69,18,68,24,31,8,48,60,74,3,61,9,41,45,12,71,58,80,49,13,78,16,11,79,40,72,53]
private def backward : Array (Fin 81) := #[35,41,38,63,26,49,44,47,59,65,34,76,68,73,50,25,75,39,55,9,10,18,0,4,57,21,17,51,7,30,40,58,52,6,33,15,14,24,1,42,78,66,22,3,20,67,8,2,60,72,46,48,5,80,23,37,12,28,70,16,61,64,27,53,19,13,45,36,56,54,32,69,79,29,62,11,31,43,74,77,71]
private def direct (i : Fin 81) := forward[i.val]?.getD 0
private def reverse (i : Fin 81) := backward[i.val]?.getD 0
def record : Board 9 :=
  let f : Equiv.Perm (Fin 81) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=9) (n:=9)).symm
theorem value : siteScore record = 298864 := by
  rw [unordered,show GridR1.score record = 298864 from by decide +kernel];rfl
private theorem h29x31 : Peers 81 29 31 :=
  ⟨by decide,by decide,by decide,by decide⟩

def b1 : Board 9 := h29x31.move record
theorem val1 : siteScore b1 = 298864 :=
  (equal_pair h29x31 record 28 57 30 61
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

private theorem rigid29 : Rigid (28 : Label 9) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 9, 29 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 28)
    j ((h 29 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (28 : Label 9)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid60 : Rigid (59 : Label 9) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 9, 30 ∣ Paired.num j → 20 ∣ Paired.num j → j = 59)
    j ((h 30 (by decide) (by decide)).mp (by decide))
    ((h 20 (by decide) (by decide)).mp (by decide))

def family : Fin 2 → Board 9 := ![record,b1]
private def u : Fin 1 → Label 9 := ![28]
private def v : Fin 1 → Label 9 := ![59]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 9) family u v
  · intro j; fin_cases j
    · exact rigid29
  · intro j; fin_cases j
    · exact rigid60
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 298864 := by
  intro i; fin_cases i
  · exact value
  · exact val1

end
end Orbits9
#check Orbits9.attain
#print axioms Orbits9.different
#print axioms Orbits9.attain
