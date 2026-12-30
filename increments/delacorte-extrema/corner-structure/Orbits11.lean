import BlockPairs

/- Order 11. The seed is the original R1 lower-bound grid. -/
namespace Orbits11
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section

private def forward : Array (Fin 121) := #[71,51,83,27,47,95,93,29,35,64,74,114,52,104,106,42,84,4,68,76,14,45,57,77,91,78,86,89,63,8,69,116,107,75,65,118,36,53,23,88,39,112,73,44,20,30,81,99,67,33,31,117,40,108,13,22,97,102,94,0,58,26,43,55,105,7,72,5,16,2,61,21,38,41,6,115,18,32,82,1,34,92,60,10,24,46,56,87,49,110,17,101,85,28,15,9,50,54,66,98,59,100,62,3,111,79,48,11,37,119,103,109,70,12,96,19,113,25,90,120,80]
private def backward : Array (Fin 121) := #[59,79,69,103,17,67,74,65,29,95,83,107,113,54,20,94,68,90,76,115,44,71,55,38,84,117,61,3,93,7,45,50,77,49,80,8,36,108,72,40,52,73,15,62,43,21,85,4,106,88,96,1,12,37,97,63,86,22,60,100,82,70,102,28,9,34,98,48,18,30,112,0,66,42,10,33,19,23,25,105,120,46,78,2,16,92,26,87,39,27,118,24,81,6,58,5,114,56,99,47,101,91,57,110,13,64,14,32,53,111,89,104,41,116,11,75,31,51,35,109,119]
private def direct (i : Fin 121) := forward[i.val]?.getD 0
private def reverse (i : Fin 121) := backward[i.val]?.getD 0
def record : Board 11 :=
  let f : Equiv.Perm (Fin 121) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=11) (n:=11)).symm
theorem value : siteScore record = 1101739 := by
  rw [unordered,show GridR1.score record = 1101739 from by decide +kernel];rfl
private theorem h41x43 : Peers 121 41 43 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h41x47 : Peers 121 41 47 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h43x47 : Peers 121 43 47 :=
  ⟨by decide,by decide,by decide,by decide⟩

def b1 : Board 11 := h41x43.move record
theorem val1 : siteScore b1 = 1101739 :=
  (equal_pair h41x43 record 40 81 42 85
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b2 : Board 11 := h41x47.move record
theorem val2 : siteScore b2 = 1101739 :=
  (equal_pair h41x47 record 40 81 46 93
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b3 : Board 11 := h43x47.move record
theorem val3 : siteScore b3 = 1101739 :=
  (equal_pair h43x47 record 42 85 46 93
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b4 : Board 11 := h41x47.move b1
theorem val4 : siteScore b4 = 1101739 :=
  (equal_pair h41x47 b1 40 81 46 93
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

def b5 : Board 11 := h43x47.move b1
theorem val5 : siteScore b5 = 1101739 :=
  (equal_pair h43x47 b1 42 85 46 93
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

private theorem rigid41 : Rigid (40 : Label 11) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 11, 41 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 40)
    j ((h 41 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (40 : Label 11)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid43 : Rigid (42 : Label 11) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 11, 43 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 42)
    j ((h 43 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (42 : Label 11)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid120 : Rigid (119 : Label 11) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 11, 60 ∣ Paired.num j → 40 ∣ Paired.num j → j = 119)
    j ((h 60 (by decide) (by decide)).mp (by decide))
    ((h 40 (by decide) (by decide)).mp (by decide))

def family : Fin 6 → Board 11 := ![record,b1,b2,b3,b4,b5]
private def u : Fin 2 → Label 11 := ![40,42]
private def v : Fin 2 → Label 11 := ![119,119]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 11) family u v
  · intro j; fin_cases j
    · exact rigid41
    · exact rigid43
  · intro j; fin_cases j
    · exact rigid120
    · exact rigid120
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 1101739 := by
  intro i; fin_cases i
  · exact value
  · exact val1
  · exact val2
  · exact val3
  · exact val4
  · exact val5

end
end Orbits11
#check Orbits11.attain
#print axioms Orbits11.different
#print axioms Orbits11.attain
