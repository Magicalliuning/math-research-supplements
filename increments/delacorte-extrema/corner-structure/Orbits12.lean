import BlockPairs

/- Order 12. The seed is the original R1 lower-bound grid. -/
namespace Orbits12
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section

private def forward : Array (Fin 144) := #[52,88,68,44,63,45,51,50,113,126,40,60,43,16,94,49,56,59,102,6,117,61,99,136,116,124,26,71,41,140,103,34,15,85,83,108,75,82,110,48,42,96,100,84,95,33,29,9,70,109,97,25,80,121,37,130,128,111,101,133,87,18,14,122,129,13,39,7,106,35,74,0,91,114,5,123,127,107,90,141,46,81,89,10,32,93,115,8,79,1,73,138,28,86,38,120,78,72,139,22,77,47,76,118,24,62,67,23,66,119,31,12,65,3,17,20,4,30,125,11,92,57,98,137,112,142,64,21,27,2,55,131,19,104,134,135,54,36,53,132,105,69,58,143]
private def backward : Array (Fin 144) := #[71,89,129,113,116,74,19,67,87,47,83,119,111,65,62,32,13,114,61,132,115,127,99,107,104,51,26,128,92,46,117,110,84,45,31,69,137,54,94,66,10,28,40,12,3,5,80,101,39,15,7,6,0,138,136,130,16,121,142,17,11,21,105,4,126,112,108,106,2,141,48,27,97,90,70,36,102,100,96,88,52,81,37,34,43,33,93,60,1,82,78,72,120,85,14,44,41,50,122,22,42,58,18,30,133,140,68,77,35,49,38,57,124,8,73,86,24,20,103,109,95,53,63,75,25,118,9,76,56,64,55,131,139,59,134,135,23,123,91,98,29,79,125,143]
private def direct (i : Fin 144) := forward[i.val]?.getD 0
private def reverse (i : Fin 144) := backward[i.val]?.getD 0
def record : Board 12 :=
  let f : Equiv.Perm (Fin 144) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=12) (n:=12)).symm
theorem value : siteScore record = 1936342 := by
  rw [unordered,show GridR1.score record = 1936342 from by decide +kernel];rfl
private theorem h53x59 : Peers 144 53 59 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h67x71 : Peers 144 67 71 :=
  ⟨by decide,by decide,by decide,by decide⟩

def b1 : Board 12 := h53x59.move record
theorem val1 : siteScore b1 = 1936342 :=
  (equal_pair h53x59 record 52 105 58 117
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b2 : Board 12 := h67x71.move record
theorem val2 : siteScore b2 = 1936342 :=
  (equal_pair h67x71 record 66 133 70 141
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b3 : Board 12 := h67x71.move b1
theorem val3 : siteScore b3 = 1936342 :=
  (equal_pair h67x71 b1 66 133 70 141
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

private theorem rigid53 : Rigid (52 : Label 12) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 12, 53 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 52)
    j ((h 53 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (52 : Label 12)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid67 : Rigid (66 : Label 12) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 12, 67 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 66)
    j ((h 67 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (66 : Label 12)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid120 : Rigid (119 : Label 12) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 12, 60 ∣ Paired.num j → 40 ∣ Paired.num j → j = 119)
    j ((h 60 (by decide) (by decide)).mp (by decide))
    ((h 40 (by decide) (by decide)).mp (by decide))

def family : Fin 4 → Board 12 := ![record,b1,b2,b3]
private def u : Fin 2 → Label 12 := ![52,66]
private def v : Fin 2 → Label 12 := ![119,119]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 12) family u v
  · intro j; fin_cases j
    · exact rigid53
    · exact rigid67
  · intro j; fin_cases j
    · exact rigid120
    · exact rigid120
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 1936342 := by
  intro i; fin_cases i
  · exact value
  · exact val1
  · exact val2
  · exact val3

end
end Orbits12
#check Orbits12.attain
#print axioms Orbits12.different
#print axioms Orbits12.attain
