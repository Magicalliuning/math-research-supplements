import CompactTen
import Single47
import Single84
import Single102
import Single109
import Single141
import Single142
import Single177
import Single197
import Single205
import Single215
import Single226
import Single242
import Single249
import Single262
import Single268
import Single321
import Single322
import Single329
import Single339
import Single340
import Single346
import Single348
import Single374
import Single375
import Single449
import Single500
import Single513
import Single532
import Single535
import Single571
import Single616
import Single648
import Single654
import Single665
import Single688
import Double208
import Double209
import Double252
import Double253
import Double271
import Double272
import Double276
import Double278
import Double441
import Double442
import Double490
import Double491
import Double511
import Double512
import Double519
import Double520
import Double521
import Double522
import Double523
import Double566
import Double567
import Double606
import Double607
import Double627
import Double628
import Double635
import Double636
import Double637
import Double638
import Double639
import Double640
import Double641
import Double657
import Double658
import Double659
import Double674
import Double675
import Double681
import Double682
import Double683
import Double684
import Double685
import Double686
import Double687
import Double690
import Double694
import Double695
import Double700
import Double701
import Double702
import Double703
import Double704
import Double705
import Double707
import Double708
import Double709
import Double710
import Double711
import Double712
import Double714

namespace V13.BranchTen
open Registry (Word)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def afterPair60 : Fin 29 → Fin 124 :=
  ![4,5,6,14,21,26,29,30,31,32,33,34,35,42,44,45,46,47,64,65,68,69,85,111,118,120,121,122,123]

theorem pairsReduce60 : attainable 10 ↔ ∃ i, realizations (afterPair60 i) := by
  rw [tenLists]
  constructor
  · rintro ⟨j,h⟩
    fin_cases j
    · exact False.elim ((concrete 0).mp T47.doneCase h)
    · exact False.elim ((concrete 1).mp T84.doneCase h)
    · exact False.elim ((concrete 2).mp T102.doneCase h)
    · exact False.elim ((concrete 3).mp T109.doneCase h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact False.elim ((concrete 7).mp T141.doneCase h)
    · exact False.elim ((concrete 8).mp T142.doneCase h)
    · exact False.elim ((concrete 9).mp T177.doneCase h)
    · exact False.elim ((concrete 10).mp T197.doneCase h)
    · exact False.elim ((concrete 11).mp T205.doneCase h)
    · exact False.elim ((concrete 12).mp T208.doneCase h)
    · exact False.elim ((concrete 13).mp T209.doneCase h)
    · exact ⟨3,h⟩
    · exact False.elim ((concrete 15).mp T215.doneCase h)
    · exact False.elim ((concrete 16).mp T226.doneCase h)
    · exact False.elim ((concrete 17).mp T242.doneCase h)
    · exact False.elim ((concrete 18).mp T249.doneCase h)
    · exact False.elim ((concrete 19).mp T252.doneCase h)
    · exact False.elim ((concrete 20).mp T253.doneCase h)
    · exact ⟨4,h⟩
    · exact False.elim ((concrete 22).mp T262.doneCase h)
    · exact False.elim ((concrete 23).mp T268.doneCase h)
    · exact False.elim ((concrete 24).mp T271.doneCase h)
    · exact False.elim ((concrete 25).mp T272.doneCase h)
    · exact ⟨5,h⟩
    · exact False.elim ((concrete 27).mp T276.doneCase h)
    · exact False.elim ((concrete 28).mp T278.doneCase h)
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
    · exact ⟨8,h⟩
    · exact ⟨9,h⟩
    · exact ⟨10,h⟩
    · exact ⟨11,h⟩
    · exact ⟨12,h⟩
    · exact False.elim ((concrete 36).mp T321.doneCase h)
    · exact False.elim ((concrete 37).mp T322.doneCase h)
    · exact False.elim ((concrete 38).mp T329.doneCase h)
    · exact False.elim ((concrete 39).mp T339.doneCase h)
    · exact False.elim ((concrete 40).mp T340.doneCase h)
    · exact False.elim ((concrete 41).mp T346.doneCase h)
    · exact ⟨13,h⟩
    · exact False.elim ((concrete 43).mp T348.doneCase h)
    · exact ⟨14,h⟩
    · exact ⟨15,h⟩
    · exact ⟨16,h⟩
    · exact ⟨17,h⟩
    · exact False.elim ((concrete 48).mp T374.doneCase h)
    · exact False.elim ((concrete 49).mp T375.doneCase h)
    · exact False.elim ((concrete 50).mp T441.doneCase h)
    · exact False.elim ((concrete 51).mp T442.doneCase h)
    · exact False.elim ((concrete 52).mp T449.doneCase h)
    · exact False.elim ((concrete 53).mp T490.doneCase h)
    · exact False.elim ((concrete 54).mp T491.doneCase h)
    · exact False.elim ((concrete 55).mp T500.doneCase h)
    · exact False.elim ((concrete 56).mp T511.doneCase h)
    · exact False.elim ((concrete 57).mp T512.doneCase h)
    · exact False.elim ((concrete 58).mp T513.doneCase h)
    · exact False.elim ((concrete 59).mp T519.doneCase h)
    · exact False.elim ((concrete 60).mp T520.doneCase h)
    · exact False.elim ((concrete 61).mp T521.doneCase h)
    · exact False.elim ((concrete 62).mp T522.doneCase h)
    · exact False.elim ((concrete 63).mp T523.doneCase h)
    · exact ⟨18,h⟩
    · exact ⟨19,h⟩
    · exact False.elim ((concrete 66).mp T532.doneCase h)
    · exact False.elim ((concrete 67).mp T535.doneCase h)
    · exact ⟨20,h⟩
    · exact ⟨21,h⟩
    · exact False.elim ((concrete 70).mp T566.doneCase h)
    · exact False.elim ((concrete 71).mp T567.doneCase h)
    · exact False.elim ((concrete 72).mp T571.doneCase h)
    · exact False.elim ((concrete 73).mp T606.doneCase h)
    · exact False.elim ((concrete 74).mp T607.doneCase h)
    · exact False.elim ((concrete 75).mp T616.doneCase h)
    · exact False.elim ((concrete 76).mp T627.doneCase h)
    · exact False.elim ((concrete 77).mp T628.doneCase h)
    · exact False.elim ((concrete 78).mp T635.doneCase h)
    · exact False.elim ((concrete 79).mp T636.doneCase h)
    · exact False.elim ((concrete 80).mp T637.doneCase h)
    · exact False.elim ((concrete 81).mp T638.doneCase h)
    · exact False.elim ((concrete 82).mp T639.doneCase h)
    · exact False.elim ((concrete 83).mp T640.doneCase h)
    · exact False.elim ((concrete 84).mp T641.doneCase h)
    · exact ⟨22,h⟩
    · exact False.elim ((concrete 86).mp T648.doneCase h)
    · exact False.elim ((concrete 87).mp T654.doneCase h)
    · exact False.elim ((concrete 88).mp T657.doneCase h)
    · exact False.elim ((concrete 89).mp T658.doneCase h)
    · exact False.elim ((concrete 90).mp T659.doneCase h)
    · exact False.elim ((concrete 91).mp T665.doneCase h)
    · exact False.elim ((concrete 92).mp T674.doneCase h)
    · exact False.elim ((concrete 93).mp T675.doneCase h)
    · exact False.elim ((concrete 94).mp T681.doneCase h)
    · exact False.elim ((concrete 95).mp T682.doneCase h)
    · exact False.elim ((concrete 96).mp T683.doneCase h)
    · exact False.elim ((concrete 97).mp T684.doneCase h)
    · exact False.elim ((concrete 98).mp T685.doneCase h)
    · exact False.elim ((concrete 99).mp T686.doneCase h)
    · exact False.elim ((concrete 100).mp T687.doneCase h)
    · exact False.elim ((concrete 101).mp T688.doneCase h)
    · exact False.elim ((concrete 102).mp T690.doneCase h)
    · exact False.elim ((concrete 103).mp T694.doneCase h)
    · exact False.elim ((concrete 104).mp T695.doneCase h)
    · exact False.elim ((concrete 105).mp T700.doneCase h)
    · exact False.elim ((concrete 106).mp T701.doneCase h)
    · exact False.elim ((concrete 107).mp T702.doneCase h)
    · exact False.elim ((concrete 108).mp T703.doneCase h)
    · exact False.elim ((concrete 109).mp T704.doneCase h)
    · exact False.elim ((concrete 110).mp T705.doneCase h)
    · exact ⟨23,h⟩
    · exact False.elim ((concrete 112).mp T707.doneCase h)
    · exact False.elim ((concrete 113).mp T708.doneCase h)
    · exact False.elim ((concrete 114).mp T709.doneCase h)
    · exact False.elim ((concrete 115).mp T710.doneCase h)
    · exact False.elim ((concrete 116).mp T711.doneCase h)
    · exact False.elim ((concrete 117).mp T712.doneCase h)
    · exact ⟨24,h⟩
    · exact False.elim ((concrete 119).mp T714.doneCase h)
    · exact ⟨25,h⟩
    · exact ⟨26,h⟩
    · exact ⟨27,h⟩
    · exact ⟨28,h⟩
  rintro ⟨i,h⟩
  exact ⟨afterPair60 i,h⟩

theorem pairsLower60 : 11 ≤ minimum ↔ ∀ i, ¬realizations (afterPair60 i) := by
  rw [lower_iff,← ten_iff,pairsReduce60,not_exists]

end V13.BranchTen
#check V13.BranchTen.pairsLower60
#print axioms V13.BranchTen.pairsReduce60
#print axioms V13.BranchTen.pairsLower60
