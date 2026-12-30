import PairAfter60
import Extra112
import Extra113
import Extra347
import Extra349
import Extra706

namespace V13.BranchTen
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
def split24 : Fin 24 → Fin 124 :=
  ![6,14,21,26,29,30,31,32,33,34,35,45,46,47,64,65,68,69,85,118,120,121,122,123]

theorem final24 : attainable 10 ↔ ∃ j, realizations (split24 j) := by
  rw [pairsReduce60]
  constructor
  · rintro ⟨j,h⟩
    fin_cases j
    · exact False.elim ((concrete 4).mp T112.doneCase h)
    · exact False.elim ((concrete 5).mp T113.doneCase h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
    · exact ⟨8,h⟩
    · exact ⟨9,h⟩
    · exact ⟨10,h⟩
    · exact False.elim ((concrete 42).mp T347.doneCase h)
    · exact False.elim ((concrete 44).mp T349.doneCase h)
    · exact ⟨11,h⟩
    · exact ⟨12,h⟩
    · exact ⟨13,h⟩
    · exact ⟨14,h⟩
    · exact ⟨15,h⟩
    · exact ⟨16,h⟩
    · exact ⟨17,h⟩
    · exact ⟨18,h⟩
    · exact False.elim ((concrete 111).mp T706.doneCase h)
    · exact ⟨19,h⟩
    · exact ⟨20,h⟩
    · exact ⟨21,h⟩
    · exact ⟨22,h⟩
    · exact ⟨23,h⟩
  rintro ⟨j,h⟩
  fin_cases j
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩
  · exact ⟨6,h⟩
  · exact ⟨7,h⟩
  · exact ⟨8,h⟩
  · exact ⟨9,h⟩
  · exact ⟨10,h⟩
  · exact ⟨11,h⟩
  · exact ⟨12,h⟩
  · exact ⟨15,h⟩
  · exact ⟨16,h⟩
  · exact ⟨17,h⟩
  · exact ⟨18,h⟩
  · exact ⟨19,h⟩
  · exact ⟨20,h⟩
  · exact ⟨21,h⟩
  · exact ⟨22,h⟩
  · exact ⟨24,h⟩
  · exact ⟨25,h⟩
  · exact ⟨26,h⟩
  · exact ⟨27,h⟩
  · exact ⟨28,h⟩

theorem lower24 : 11 ≤ minimum ↔ ∀ j, ¬realizations (split24 j) := by
  rw [lower_iff,← ten_iff,final24,not_exists]

end V13.BranchTen
#check V13.BranchTen.final24
#check V13.BranchTen.lower24
#print axioms V13.BranchTen.final24
#print axioms V13.BranchTen.lower24
