import Ten
import Attach1At0

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem ten_iff : ¬attainable 10 ↔ pending :=
  ⟨fun h _ => Family.all_of_impossible h _,fun h => Family.finish (no1_0 h)⟩

theorem lower_iff : 11 ≤ minimum ↔ pending := by
  rw [← ten_iff]
  constructor
  · intro lo h
    have le : minimum ≤ 10 := least.2 h
    omega
  intro no
  have lb := intervalTen.1
  have ne : minimum ≠ 10 := fun e => no (e ▸ (show attainable minimum from least.1))
  omega

end V13.BranchTen

#print V13.BranchTen.pending
#print V13.Family.reject
#check V13.BranchTen.ten_iff
#check V13.BranchTen.lower_iff
#print axioms V13.BranchTen.ten_iff
#print axioms V13.BranchTen.lower_iff
