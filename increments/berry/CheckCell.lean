import Cell
open BerryGrid

set_option maxHeartbeats 0 in
theorem exact_probe : (cell 20 16 1 49 21 269).2 < (cell 20 16 1 49 21 269).1 := by
  decide +kernel
#print axioms exact_probe
