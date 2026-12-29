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

namespace V13.BranchTen
open Registry (Word)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def after20 : Fin 104 → Fin 124 :=
  ![4,5,6,12,13,14,19,20,21,24,25,26,27,28,29,30,31,32,33,34,35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123]

theorem reduce20 : attainable 10 ↔ ∃ i, realizations (after20 i) := by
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
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact False.elim ((concrete 15).mp T215.doneCase h)
    · exact False.elim ((concrete 16).mp T226.doneCase h)
    · exact False.elim ((concrete 17).mp T242.doneCase h)
    · exact False.elim ((concrete 18).mp T249.doneCase h)
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
    · exact ⟨8,h⟩
    · exact False.elim ((concrete 22).mp T262.doneCase h)
    · exact False.elim ((concrete 23).mp T268.doneCase h)
    · exact ⟨9,h⟩
    · exact ⟨10,h⟩
    · exact ⟨11,h⟩
    · exact ⟨12,h⟩
    · exact ⟨13,h⟩
    · exact ⟨14,h⟩
    · exact ⟨15,h⟩
    · exact ⟨16,h⟩
    · exact ⟨17,h⟩
    · exact ⟨18,h⟩
    · exact ⟨19,h⟩
    · exact ⟨20,h⟩
    · exact False.elim ((concrete 36).mp T321.doneCase h)
    · exact False.elim ((concrete 37).mp T322.doneCase h)
    · exact False.elim ((concrete 38).mp T329.doneCase h)
    · exact False.elim ((concrete 39).mp T339.doneCase h)
    · exact False.elim ((concrete 40).mp T340.doneCase h)
    · exact ⟨21,h⟩
    · exact ⟨22,h⟩
    · exact ⟨23,h⟩
    · exact ⟨24,h⟩
    · exact ⟨25,h⟩
    · exact ⟨26,h⟩
    · exact ⟨27,h⟩
    · exact ⟨28,h⟩
    · exact ⟨29,h⟩
    · exact ⟨30,h⟩
    · exact ⟨31,h⟩
    · exact ⟨32,h⟩
    · exact ⟨33,h⟩
    · exact ⟨34,h⟩
    · exact ⟨35,h⟩
    · exact ⟨36,h⟩
    · exact ⟨37,h⟩
    · exact ⟨38,h⟩
    · exact ⟨39,h⟩
    · exact ⟨40,h⟩
    · exact ⟨41,h⟩
    · exact ⟨42,h⟩
    · exact ⟨43,h⟩
    · exact ⟨44,h⟩
    · exact ⟨45,h⟩
    · exact ⟨46,h⟩
    · exact ⟨47,h⟩
    · exact ⟨48,h⟩
    · exact ⟨49,h⟩
    · exact ⟨50,h⟩
    · exact ⟨51,h⟩
    · exact ⟨52,h⟩
    · exact ⟨53,h⟩
    · exact ⟨54,h⟩
    · exact ⟨55,h⟩
    · exact ⟨56,h⟩
    · exact ⟨57,h⟩
    · exact ⟨58,h⟩
    · exact ⟨59,h⟩
    · exact ⟨60,h⟩
    · exact ⟨61,h⟩
    · exact ⟨62,h⟩
    · exact ⟨63,h⟩
    · exact ⟨64,h⟩
    · exact ⟨65,h⟩
    · exact ⟨66,h⟩
    · exact ⟨67,h⟩
    · exact ⟨68,h⟩
    · exact ⟨69,h⟩
    · exact ⟨70,h⟩
    · exact ⟨71,h⟩
    · exact ⟨72,h⟩
    · exact ⟨73,h⟩
    · exact ⟨74,h⟩
    · exact ⟨75,h⟩
    · exact ⟨76,h⟩
    · exact ⟨77,h⟩
    · exact ⟨78,h⟩
    · exact ⟨79,h⟩
    · exact ⟨80,h⟩
    · exact ⟨81,h⟩
    · exact ⟨82,h⟩
    · exact ⟨83,h⟩
    · exact ⟨84,h⟩
    · exact ⟨85,h⟩
    · exact ⟨86,h⟩
    · exact ⟨87,h⟩
    · exact ⟨88,h⟩
    · exact ⟨89,h⟩
    · exact ⟨90,h⟩
    · exact ⟨91,h⟩
    · exact ⟨92,h⟩
    · exact ⟨93,h⟩
    · exact ⟨94,h⟩
    · exact ⟨95,h⟩
    · exact ⟨96,h⟩
    · exact ⟨97,h⟩
    · exact ⟨98,h⟩
    · exact ⟨99,h⟩
    · exact ⟨100,h⟩
    · exact ⟨101,h⟩
    · exact ⟨102,h⟩
    · exact ⟨103,h⟩
  rintro ⟨i,h⟩
  exact ⟨after20 i,h⟩

theorem lower20 : 11 ≤ minimum ↔ ∀ i, ¬realizations (after20 i) := by
  rw [lower_iff,← ten_iff,reduce20,not_exists]

end V13.BranchTen
#check V13.BranchTen.lower20
#print axioms V13.BranchTen.reduce20
#print axioms V13.BranchTen.lower20
