import BlockPairs

/- Order 13. The seed is the original R1 lower-bound grid. -/
namespace Orbits13
open PrimeExchange DelacorteRadialBound
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
noncomputable section

private def forward : Array (Fin 169) := #[57,109,73,107,59,135,60,106,31,49,45,140,43,89,102,76,122,78,56,146,147,29,125,160,137,66,92,163,124,52,46,90,105,127,152,129,94,18,53,141,47,9,99,161,104,119,68,38,34,7,63,103,121,37,6,3,17,139,112,155,108,133,23,77,21,154,81,50,151,144,87,25,123,35,15,22,118,24,74,10,16,115,113,1,54,33,67,64,111,11,148,128,126,136,114,2,110,65,5,39,98,27,97,8,14,101,96,26,95,117,75,130,86,164,41,28,116,55,19,0,100,61,134,36,138,157,85,91,120,159,84,13,149,88,165,131,83,4,82,12,48,80,150,156,62,32,153,132,72,167,71,145,162,51,79,143,70,93,30,158,20,166,69,40,142,42,58,168,44]
private def backward : Array (Fin 169) := #[119,83,95,55,137,98,54,49,103,41,79,89,139,131,104,74,80,56,37,118,160,64,75,62,77,71,107,101,115,21,158,8,145,85,48,73,123,53,47,99,163,114,165,12,168,10,30,40,140,9,67,153,29,38,84,117,18,0,166,4,6,121,144,50,87,97,25,86,46,162,156,150,148,2,78,110,15,63,17,154,141,66,138,136,130,126,112,70,133,13,31,127,26,157,36,108,106,102,100,42,120,105,14,51,44,32,7,3,60,1,96,88,58,82,94,81,116,109,76,45,128,52,16,72,28,22,92,33,91,35,111,135,147,61,122,5,93,24,124,57,11,39,164,155,69,151,19,20,90,132,142,68,34,146,65,59,143,125,159,129,23,43,152,27,113,134,161,149,167]
private def direct (i : Fin 169) := forward[i.val]?.getD 0
private def reverse (i : Fin 169) := backward[i.val]?.getD 0
def record : Board 13 :=
  let f : Equiv.Perm (Fin 169) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=13) (n:=13)).symm
theorem value : siteScore record = 3216080 := by
  rw [unordered,show GridR1.score record = 3216080 from by decide +kernel];rfl
private theorem h59x61 : Peers 169 59 61 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h67x71 : Peers 169 67 71 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h67x73 : Peers 169 67 73 :=
  ⟨by decide,by decide,by decide,by decide⟩
private theorem h71x73 : Peers 169 71 73 :=
  ⟨by decide,by decide,by decide,by decide⟩

def b1 : Board 13 := h59x61.move record
theorem val1 : siteScore b1 = 3216080 :=
  (equal_pair h59x61 record 58 117 60 121
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b2 : Board 13 := h67x71.move record
theorem val2 : siteScore b2 = 3216080 :=
  (equal_pair h67x71 record 66 133 70 141
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b3 : Board 13 := h67x73.move record
theorem val3 : siteScore b3 = 3216080 :=
  (equal_pair h67x73 record 66 133 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b4 : Board 13 := h71x73.move record
theorem val4 : siteScore b4 = 3216080 :=
  (equal_pair h71x73 record 70 141 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans value

def b5 : Board 13 := h67x71.move b1
theorem val5 : siteScore b5 = 3216080 :=
  (equal_pair h67x71 b1 66 133 70 141
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

def b6 : Board 13 := h67x73.move b1
theorem val6 : siteScore b6 = 3216080 :=
  (equal_pair h67x73 b1 66 133 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

def b7 : Board 13 := h71x73.move b1
theorem val7 : siteScore b7 = 3216080 :=
  (equal_pair h71x73 b1 70 141 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val1

def b8 : Board 13 := h67x73.move b2
theorem val8 : siteScore b8 = 3216080 :=
  (equal_pair h67x73 b2 66 133 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val2

def b9 : Board 13 := h71x73.move b2
theorem val9 : siteScore b9 = 3216080 :=
  (equal_pair h71x73 b2 70 141 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val2

def b10 : Board 13 := h67x73.move b5
theorem val10 : siteScore b10 = 3216080 :=
  (equal_pair h67x73 b5 66 133 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val5

def b11 : Board 13 := h71x73.move b5
theorem val11 : siteScore b11 = 3216080 :=
  (equal_pair h71x73 b5 70 141 72 145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans val5

private theorem rigid59 : Rigid (58 : Label 13) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 13, 59 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 58)
    j ((h 59 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (58 : Label 13)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid67 : Rigid (66 : Label 13) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 13, 67 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 66)
    j ((h 67 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (66 : Label 13)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid71 : Rigid (70 : Label 13) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 13, 71 ∣ Paired.num j → ¬ 2 ∣ Paired.num j → j = 70)
    j ((h 71 (by decide) (by decide)).mp (by decide))
    (fun e => (by decide : ¬ 2 ∣ Paired.num (70 : Label 13)) ((h 2 (by decide) (by decide)).mpr e))

private theorem rigid120 : Rigid (119 : Label 13) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 13, 60 ∣ Paired.num j → 40 ∣ Paired.num j → j = 119)
    j ((h 60 (by decide) (by decide)).mp (by decide))
    ((h 40 (by decide) (by decide)).mp (by decide))

private theorem rigid140 : Rigid (139 : Label 13) := by
  intro j h
  exact (by decide +kernel : ∀ j : Label 13, 70 ∣ Paired.num j → 28 ∣ Paired.num j → j = 139)
    j ((h 70 (by decide) (by decide)).mp (by decide))
    ((h 28 (by decide) (by decide)).mp (by decide))

def family : Fin 12 → Board 13 := ![record,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
private def u : Fin 6 → Label 13 := ![58,58,66,66,70,70]
private def v : Fin 6 → Label 13 := ![119,139,119,139,119,139]

theorem different : Separate family := by
  apply certify (by decide : 3 ≤ 13) family u v
  · intro j; fin_cases j
    · exact rigid59
    · exact rigid59
    · exact rigid67
    · exact rigid67
    · exact rigid71
    · exact rigid71
  · intro j; fin_cases j
    · exact rigid120
    · exact rigid140
    · exact rigid120
    · exact rigid140
    · exact rigid120
    · exact rigid140
  · decide +kernel

theorem attain : ∀ i, siteScore (family i) = 3216080 := by
  intro i; fin_cases i
  · exact value
  · exact val1
  · exact val2
  · exact val3
  · exact val4
  · exact val5
  · exact val6
  · exact val7
  · exact val8
  · exact val9
  · exact val10
  · exact val11

end
end Orbits13
#check Orbits13.attain
#print axioms Orbits13.different
#print axioms Orbits13.attain
